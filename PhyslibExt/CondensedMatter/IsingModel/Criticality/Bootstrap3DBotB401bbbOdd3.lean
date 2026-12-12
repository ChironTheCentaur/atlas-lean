/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.5184]x[1.32875,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_01bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_01bbb_od3_0 :
    b4_01bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_1 :
    b4_01bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_2 :
    b4_01bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_3 :
    b4_01bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_4 :
    b4_01bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_5 :
    b4_01bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_6 :
    b4_01bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_7 :
    b4_01bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_8 :
    b4_01bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_9 :
    b4_01bbb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_10 :
    b4_01bbb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_11 :
    b4_01bbb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_12 :
    b4_01bbb_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_13 :
    b4_01bbb_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_14 :
    b4_01bbb_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_15 :
    b4_01bbb_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_16 :
    b4_01bbb_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_17 :
    b4_01bbb_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_18 :
    b4_01bbb_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_19 :
    b4_01bbb_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_20 :
    b4_01bbb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_21 :
    b4_01bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_22 :
    b4_01bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_23 :
    b4_01bbb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_24 :
    b4_01bbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_25 :
    b4_01bbb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_26 :
    b4_01bbb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_27 :
    b4_01bbb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_28 :
    b4_01bbb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_29 :
    b4_01bbb_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_30 :
    b4_01bbb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_31 :
    b4_01bbb_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_32 :
    b4_01bbb_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_33 :
    b4_01bbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_34 :
    b4_01bbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_35 :
    b4_01bbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_36 :
    b4_01bbb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_37 :
    b4_01bbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_38 :
    b4_01bbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_39 :
    b4_01bbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_40 :
    b4_01bbb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_41 :
    b4_01bbb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_42 :
    b4_01bbb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_43 :
    b4_01bbb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_44 :
    b4_01bbb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_45 :
    b4_01bbb_odBoxOk 3
      ⟨155, 156, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_46 :
    b4_01bbb_odBoxOk 3
      ⟨156, 157, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_47 :
    b4_01bbb_odBoxOk 3
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_48 :
    b4_01bbb_odBoxOk 3
      ⟨158, 159, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_49 :
    b4_01bbb_odBoxOk 3
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_50 :
    b4_01bbb_odBoxOk 3
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_51 :
    b4_01bbb_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_52 :
    b4_01bbb_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_53 :
    b4_01bbb_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_54 :
    b4_01bbb_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_55 :
    b4_01bbb_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_56 :
    b4_01bbb_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_57 :
    b4_01bbb_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_58 :
    b4_01bbb_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_59 :
    b4_01bbb_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_60 :
    b4_01bbb_odBoxOk 3
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_61 :
    b4_01bbb_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_62 :
    b4_01bbb_odBoxOk 3
      ⟨172, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_63 :
    b4_01bbb_odBoxOk 3
      ⟨173, 174, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_64 :
    b4_01bbb_odBoxOk 3
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_65 :
    b4_01bbb_odBoxOk 3
      ⟨175, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_66 :
    b4_01bbb_odBoxOk 3
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_67 :
    b4_01bbb_odBoxOk 3
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_68 :
    b4_01bbb_odBoxOk 3
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_69 :
    b4_01bbb_odBoxOk 3
      ⟨183, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_70 :
    b4_01bbb_odBoxOk 3
      ⟨185, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_71 :
    b4_01bbb_odBoxOk 3
      ⟨187, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_72 :
    b4_01bbb_odBoxOk 3
      ⟨189, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_73 :
    b4_01bbb_odBoxOk 3
      ⟨191, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_74 :
    b4_01bbb_odBoxOk 3
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_75 :
    b4_01bbb_odBoxOk 3
      ⟨195, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_76 :
    b4_01bbb_odBoxOk 3
      ⟨197, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_77 :
    b4_01bbb_odBoxOk 3
      ⟨199, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_78 :
    b4_01bbb_odBoxOk 3
      ⟨203, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_79 :
    b4_01bbb_odBoxOk 3
      ⟨207, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_80 :
    b4_01bbb_odBoxOk 3
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_81 :
    b4_01bbb_odBoxOk 3
      ⟨215, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_82 :
    b4_01bbb_odBoxOk 3
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_83 :
    b4_01bbb_odBoxOk 3
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_84 :
    b4_01bbb_odBoxOk 3
      ⟨227, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_85 :
    b4_01bbb_odBoxOk 3
      ⟨231, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_86 :
    b4_01bbb_odBoxOk 3
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_87 :
    b4_01bbb_odBoxOk 3
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_88 :
    b4_01bbb_odBoxOk 3
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_89 :
    b4_01bbb_odBoxOk 3
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_90 :
    b4_01bbb_odBoxOk 3
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_91 :
    b4_01bbb_odBoxOk 3
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_92 :
    b4_01bbb_odBoxOk 3
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_93 :
    b4_01bbb_odBoxOk 3
      ⟨263, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_94 :
    b4_01bbb_odBoxOk 3
      ⟨271, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_95 :
    b4_01bbb_odBoxOk 3
      ⟨279, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_96 :
    b4_01bbb_odBoxOk 3
      ⟨287, 295, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_97 :
    b4_01bbb_odBoxOk 3
      ⟨295, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_98 :
    b4_01bbb_odBoxOk 3
      ⟨303, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_99 :
    b4_01bbb_odBoxOk 3
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_100 :
    b4_01bbb_odBoxOk 3
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_101 :
    b4_01bbb_odBoxOk 3
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_102 :
    b4_01bbb_odBoxOk 3
      ⟨335, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_103 :
    b4_01bbb_odBoxOk 3
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_104 :
    b4_01bbb_odBoxOk 3
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_105 :
    b4_01bbb_odBoxOk 3
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_106 :
    b4_01bbb_odBoxOk 3
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_107 :
    b4_01bbb_odBoxOk 3
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_108 :
    b4_01bbb_odBoxOk 3
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_109 :
    b4_01bbb_odBoxOk 3
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_110 :
    b4_01bbb_odBoxOk 3
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_111 :
    b4_01bbb_odBoxOk 3
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_112 :
    b4_01bbb_odBoxOk 3
      ⟨415, 431, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_113 :
    b4_01bbb_odBoxOk 3
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_114 :
    b4_01bbb_odBoxOk 3
      ⟨447, 463, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_115 :
    b4_01bbb_odBoxOk 3
      ⟨463, 479, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_116 :
    b4_01bbb_odBoxOk 3
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_117 :
    b4_01bbb_odBoxOk 3
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_118 :
    b4_01bbb_odBoxOk 3
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_119 :
    b4_01bbb_odBoxOk 3
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_120 :
    b4_01bbb_odBoxOk 3
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_121 :
    b4_01bbb_odBoxOk 3
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_122 :
    b4_01bbb_odBoxOk 3
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_123 :
    b4_01bbb_odBoxOk 3
      ⟨591, 623, 32, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_124 :
    b4_01bbb_odBoxOk 3
      ⟨623, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_125 :
    b4_01bbb_odBoxOk 3
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_126 :
    b4_01bbb_odBoxOk 3
      ⟨687, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_127 :
    b4_01bbb_odBoxOk 3
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_128 :
    b4_01bbb_odBoxOk 3
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_129 :
    b4_01bbb_odBoxOk 3
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_130 :
    b4_01bbb_odBoxOk 3
      ⟨815, 847, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_131 :
    b4_01bbb_odBoxOk 3
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_132 :
    b4_01bbb_odBoxOk 3
      ⟨879, 943, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_133 :
    b4_01bbb_odBoxOk 3
      ⟨943, 1007, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_134 :
    b4_01bbb_odBoxOk 3
      ⟨1007, 1071, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_135 :
    b4_01bbb_odBoxOk 3
      ⟨1071, 1135, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_136 :
    b4_01bbb_odBoxOk 3
      ⟨1135, 1199, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_137 :
    b4_01bbb_odBoxOk 3
      ⟨1199, 1263, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_138 :
    b4_01bbb_odBoxOk 3
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_139 :
    b4_01bbb_odBoxOk 3
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_140 :
    b4_01bbb_odBoxOk 3
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_141 :
    b4_01bbb_odBoxOk 3
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_01bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      170 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      4 1 (b4_01bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_59 <|
  hr
private theorem b4_01bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      543 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      170 32 (b4_01bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_119 <|
  hr
private theorem b4_01bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      543 32 b4_01bbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_01bbb_od3_141 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_01bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01bbb_pPos b4_01bbb_pNeg b4_01bbb_pPosCol b4_01bbb_pNegCol
      10354 10368 26575 26600 20000 3
      48 1
      4 1 b4_01bbb_od3_boxes = true :=
  b4_01bbb_od3_ok_s0 <|
  b4_01bbb_od3_ok_s1 <|
  b4_01bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
