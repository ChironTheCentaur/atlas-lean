/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od2_0 :
    b6sh_07bbbba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_1 :
    b6sh_07bbbba_odBoxOk 2
      ⟨25, 26, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_2 :
    b6sh_07bbbba_odBoxOk 2
      ⟨26, 27, 8, 45, 12, 3, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_3 :
    b6sh_07bbbba_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_4 :
    b6sh_07bbbba_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_5 :
    b6sh_07bbbba_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_6 :
    b6sh_07bbbba_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_7 :
    b6sh_07bbbba_odBoxOk 2
      ⟨114, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_8 :
    b6sh_07bbbba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_9 :
    b6sh_07bbbba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_10 :
    b6sh_07bbbba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_11 :
    b6sh_07bbbba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_12 :
    b6sh_07bbbba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_13 :
    b6sh_07bbbba_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_14 :
    b6sh_07bbbba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_15 :
    b6sh_07bbbba_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_16 :
    b6sh_07bbbba_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_17 :
    b6sh_07bbbba_odBoxOk 2
      ⟨124, 125, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_18 :
    b6sh_07bbbba_odBoxOk 2
      ⟨125, 126, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_19 :
    b6sh_07bbbba_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_20 :
    b6sh_07bbbba_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_21 :
    b6sh_07bbbba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_22 :
    b6sh_07bbbba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_23 :
    b6sh_07bbbba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_24 :
    b6sh_07bbbba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_25 :
    b6sh_07bbbba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_26 :
    b6sh_07bbbba_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_27 :
    b6sh_07bbbba_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_28 :
    b6sh_07bbbba_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_29 :
    b6sh_07bbbba_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_30 :
    b6sh_07bbbba_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_31 :
    b6sh_07bbbba_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_32 :
    b6sh_07bbbba_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_33 :
    b6sh_07bbbba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_34 :
    b6sh_07bbbba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_35 :
    b6sh_07bbbba_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_36 :
    b6sh_07bbbba_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_37 :
    b6sh_07bbbba_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_38 :
    b6sh_07bbbba_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_39 :
    b6sh_07bbbba_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_40 :
    b6sh_07bbbba_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_41 :
    b6sh_07bbbba_odBoxOk 2
      ⟨274, 275, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_42 :
    b6sh_07bbbba_odBoxOk 2
      ⟨275, 276, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_43 :
    b6sh_07bbbba_odBoxOk 2
      ⟨138, 139, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_44 :
    b6sh_07bbbba_odBoxOk 2
      ⟨139, 140, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_45 :
    b6sh_07bbbba_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_46 :
    b6sh_07bbbba_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_47 :
    b6sh_07bbbba_odBoxOk 2
      ⟨142, 143, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_48 :
    b6sh_07bbbba_odBoxOk 2
      ⟨143, 144, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_49 :
    b6sh_07bbbba_odBoxOk 2
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_50 :
    b6sh_07bbbba_odBoxOk 2
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_51 :
    b6sh_07bbbba_odBoxOk 2
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_52 :
    b6sh_07bbbba_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_53 :
    b6sh_07bbbba_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_54 :
    b6sh_07bbbba_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_55 :
    b6sh_07bbbba_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_56 :
    b6sh_07bbbba_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_57 :
    b6sh_07bbbba_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_58 :
    b6sh_07bbbba_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_59 :
    b6sh_07bbbba_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_60 :
    b6sh_07bbbba_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_61 :
    b6sh_07bbbba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_62 :
    b6sh_07bbbba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_63 :
    b6sh_07bbbba_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_64 :
    b6sh_07bbbba_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_65 :
    b6sh_07bbbba_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_66 :
    b6sh_07bbbba_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_67 :
    b6sh_07bbbba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_68 :
    b6sh_07bbbba_odBoxOk 2
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_69 :
    b6sh_07bbbba_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_70 :
    b6sh_07bbbba_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_71 :
    b6sh_07bbbba_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_72 :
    b6sh_07bbbba_odBoxOk 2
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_73 :
    b6sh_07bbbba_odBoxOk 2
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_74 :
    b6sh_07bbbba_odBoxOk 2
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_75 :
    b6sh_07bbbba_odBoxOk 2
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_76 :
    b6sh_07bbbba_odBoxOk 2
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_77 :
    b6sh_07bbbba_odBoxOk 2
      ⟨172, 173, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_78 :
    b6sh_07bbbba_odBoxOk 2
      ⟨173, 174, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_79 :
    b6sh_07bbbba_odBoxOk 2
      ⟨174, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_80 :
    b6sh_07bbbba_odBoxOk 2
      ⟨175, 176, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_81 :
    b6sh_07bbbba_odBoxOk 2
      ⟨176, 177, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_82 :
    b6sh_07bbbba_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_83 :
    b6sh_07bbbba_odBoxOk 2
      ⟨355, 356, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_84 :
    b6sh_07bbbba_odBoxOk 2
      ⟨356, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_85 :
    b6sh_07bbbba_odBoxOk 2
      ⟨357, 358, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_86 :
    b6sh_07bbbba_odBoxOk 2
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_87 :
    b6sh_07bbbba_odBoxOk 2
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_88 :
    b6sh_07bbbba_odBoxOk 2
      ⟨360, 361, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_89 :
    b6sh_07bbbba_odBoxOk 2
      ⟨361, 362, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_90 :
    b6sh_07bbbba_odBoxOk 2
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_91 :
    b6sh_07bbbba_odBoxOk 2
      ⟨363, 364, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_92 :
    b6sh_07bbbba_odBoxOk 2
      ⟨364, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_93 :
    b6sh_07bbbba_odBoxOk 2
      ⟨365, 366, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_94 :
    b6sh_07bbbba_odBoxOk 2
      ⟨366, 367, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_95 :
    b6sh_07bbbba_odBoxOk 2
      ⟨367, 368, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_96 :
    b6sh_07bbbba_odBoxOk 2
      ⟨736, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_97 :
    b6sh_07bbbba_odBoxOk 2
      ⟨737, 738, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_98 :
    b6sh_07bbbba_odBoxOk 2
      ⟨738, 739, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_99 :
    b6sh_07bbbba_odBoxOk 2
      ⟨739, 740, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_100 :
    b6sh_07bbbba_odBoxOk 2
      ⟨740, 741, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_101 :
    b6sh_07bbbba_odBoxOk 2
      ⟨741, 742, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_102 :
    b6sh_07bbbba_odBoxOk 2
      ⟨742, 743, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_103 :
    b6sh_07bbbba_odBoxOk 2
      ⟨743, 744, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_104 :
    b6sh_07bbbba_odBoxOk 2
      ⟨744, 745, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_105 :
    b6sh_07bbbba_odBoxOk 2
      ⟨745, 746, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_106 :
    b6sh_07bbbba_odBoxOk 2
      ⟨746, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_107 :
    b6sh_07bbbba_odBoxOk 2
      ⟨747, 748, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_108 :
    b6sh_07bbbba_odBoxOk 2
      ⟨748, 749, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_109 :
    b6sh_07bbbba_odBoxOk 2
      ⟨749, 751, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_110 :
    b6sh_07bbbba_odBoxOk 2
      ⟨751, 753, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_111 :
    b6sh_07bbbba_odBoxOk 2
      ⟨753, 755, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_112 :
    b6sh_07bbbba_odBoxOk 2
      ⟨755, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_113 :
    b6sh_07bbbba_odBoxOk 2
      ⟨757, 759, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_114 :
    b6sh_07bbbba_odBoxOk 2
      ⟨759, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_115 :
    b6sh_07bbbba_odBoxOk 2
      ⟨761, 763, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_116 :
    b6sh_07bbbba_odBoxOk 2
      ⟨763, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_117 :
    b6sh_07bbbba_odBoxOk 2
      ⟨765, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_118 :
    b6sh_07bbbba_odBoxOk 2
      ⟨767, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_119 :
    b6sh_07bbbba_odBoxOk 2
      ⟨769, 771, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_120 :
    b6sh_07bbbba_odBoxOk 2
      ⟨771, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_121 :
    b6sh_07bbbba_odBoxOk 2
      ⟨773, 777, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_122 :
    b6sh_07bbbba_odBoxOk 2
      ⟨777, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_123 :
    b6sh_07bbbba_odBoxOk 2
      ⟨781, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_124 :
    b6sh_07bbbba_odBoxOk 2
      ⟨785, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_125 :
    b6sh_07bbbba_odBoxOk 2
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_126 :
    b6sh_07bbbba_odBoxOk 2
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_127 :
    b6sh_07bbbba_odBoxOk 2
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_128 :
    b6sh_07bbbba_odBoxOk 2
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_129 :
    b6sh_07bbbba_odBoxOk 2
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_130 :
    b6sh_07bbbba_odBoxOk 2
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_131 :
    b6sh_07bbbba_odBoxOk 2
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_132 :
    b6sh_07bbbba_odBoxOk 2
      ⟨817, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_133 :
    b6sh_07bbbba_odBoxOk 2
      ⟨821, 825, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_134 :
    b6sh_07bbbba_odBoxOk 2
      ⟨825, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_135 :
    b6sh_07bbbba_odBoxOk 2
      ⟨829, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_136 :
    b6sh_07bbbba_odBoxOk 2
      ⟨837, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_137 :
    b6sh_07bbbba_odBoxOk 2
      ⟨845, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_138 :
    b6sh_07bbbba_odBoxOk 2
      ⟨853, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_139 :
    b6sh_07bbbba_odBoxOk 2
      ⟨861, 869, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_140 :
    b6sh_07bbbba_odBoxOk 2
      ⟨869, 877, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_141 :
    b6sh_07bbbba_odBoxOk 2
      ⟨877, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_142 :
    b6sh_07bbbba_odBoxOk 2
      ⟨885, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_143 :
    b6sh_07bbbba_odBoxOk 2
      ⟨893, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_144 :
    b6sh_07bbbba_odBoxOk 2
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_145 :
    b6sh_07bbbba_odBoxOk 2
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_146 :
    b6sh_07bbbba_odBoxOk 2
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_147 :
    b6sh_07bbbba_odBoxOk 2
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_148 :
    b6sh_07bbbba_odBoxOk 2
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_149 :
    b6sh_07bbbba_odBoxOk 2
      ⟨941, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_150 :
    b6sh_07bbbba_odBoxOk 2
      ⟨949, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_151 :
    b6sh_07bbbba_odBoxOk 2
      ⟨957, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_152 :
    b6sh_07bbbba_odBoxOk 2
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_153 :
    b6sh_07bbbba_odBoxOk 2
      ⟨973, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_154 :
    b6sh_07bbbba_odBoxOk 2
      ⟨981, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_155 :
    b6sh_07bbbba_odBoxOk 2
      ⟨997, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_156 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1013, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_157 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1029, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_158 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1045, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_159 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_160 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1077, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_161 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1093, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_162 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1109, 1125, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_163 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1125, 1141, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_164 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1141, 1157, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_165 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1157, 1173, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_166 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1173, 1189, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_167 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_168 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_169 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_170 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1237, 1253, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_171 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1253, 1269, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_172 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1269, 1285, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_173 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1285, 1301, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_174 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1301, 1317, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_175 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1317, 1333, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_176 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1333, 1349, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_177 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1349, 1381, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_178 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1381, 1413, 128, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_179 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1413, 1445, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_180 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1445, 1477, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_181 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1477, 1509, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_182 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1509, 1541, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_183 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1541, 1573, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_184 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1573, 1605, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_185 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1605, 1637, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_186 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1637, 1669, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_187 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1669, 1701, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_188 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1701, 1733, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_189 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1733, 1765, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_190 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1765, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_191 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1797, 1829, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_192 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1829, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_193 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1861, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_194 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1893, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_195 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1925, 1989, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_196 :
    b6sh_07bbbba_odBoxOk 2
      ⟨1989, 2053, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_197 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2053, 2117, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_198 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2117, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_199 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_200 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_201 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_202 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_203 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_204 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_205 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_206 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_207 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2693, 2757, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_208 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2757, 2821, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_209 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2821, 2885, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_210 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2885, 2949, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_211 :
    b6sh_07bbbba_odBoxOk 2
      ⟨2949, 3077, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_212 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3077, 3205, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_213 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3205, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_214 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3333, 3461, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_215 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_216 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_217 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3717, 3845, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_218 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3845, 3973, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_219 :
    b6sh_07bbbba_odBoxOk 2
      ⟨3973, 4101, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_220 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4101, 4229, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_221 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4229, 4357, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_222 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4357, 4485, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_223 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4485, 4613, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_224 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4613, 4741, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_225 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4741, 4869, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_226 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4869, 4997, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_227 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4997, 5253, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_228 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5253, 5509, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_229 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5509, 5765, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_230 :
    b6sh_07bbbba_odBoxOk 2
      ⟨11530, 11909, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_231 :
    b6sh_07bbbba_odBoxOk 2
      ⟨11909, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      155 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      3 1 (b6sh_07bbbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_59 <|
  hr
private theorem b6sh_07bbbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      771 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      155 32 (b6sh_07bbbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_119 <|
  hr
private theorem b6sh_07bbbba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      1445 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      771 128 (b6sh_07bbbba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_179 <|
  hr
private theorem b6sh_07bbbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      1445 128 b6sh_07bbbba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od2_231 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2
      48 1
      3 1 b6sh_07bbbba_od2_boxes = true :=
  b6sh_07bbbba_od2_ok_s0 <|
  b6sh_07bbbba_od2_ok_s1 <|
  b6sh_07bbbba_od2_ok_s2 <|
  b6sh_07bbbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
