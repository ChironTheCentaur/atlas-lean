/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Core

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.5184]x[1.37925,1.380667]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5ar_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_03_od3_0 :
    b5ar_03_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_1 :
    b5ar_03_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_2 :
    b5ar_03_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_3 :
    b5ar_03_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_4 :
    b5ar_03_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_5 :
    b5ar_03_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_6 :
    b5ar_03_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_7 :
    b5ar_03_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_8 :
    b5ar_03_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_9 :
    b5ar_03_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_10 :
    b5ar_03_odBoxOk 3
      ⟨276, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_11 :
    b5ar_03_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_12 :
    b5ar_03_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_13 :
    b5ar_03_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_14 :
    b5ar_03_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_15 :
    b5ar_03_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_16 :
    b5ar_03_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_17 :
    b5ar_03_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_18 :
    b5ar_03_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_19 :
    b5ar_03_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_20 :
    b5ar_03_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_21 :
    b5ar_03_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_22 :
    b5ar_03_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_23 :
    b5ar_03_odBoxOk 3
      ⟨289, 290, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_24 :
    b5ar_03_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_25 :
    b5ar_03_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_26 :
    b5ar_03_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_27 :
    b5ar_03_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_28 :
    b5ar_03_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_29 :
    b5ar_03_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_30 :
    b5ar_03_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_31 :
    b5ar_03_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_32 :
    b5ar_03_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_33 :
    b5ar_03_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_34 :
    b5ar_03_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_35 :
    b5ar_03_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_36 :
    b5ar_03_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_37 :
    b5ar_03_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_38 :
    b5ar_03_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_39 :
    b5ar_03_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_40 :
    b5ar_03_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_41 :
    b5ar_03_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_42 :
    b5ar_03_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_43 :
    b5ar_03_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_44 :
    b5ar_03_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_45 :
    b5ar_03_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_46 :
    b5ar_03_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_47 :
    b5ar_03_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_48 :
    b5ar_03_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_49 :
    b5ar_03_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_50 :
    b5ar_03_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_51 :
    b5ar_03_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_52 :
    b5ar_03_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_53 :
    b5ar_03_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_54 :
    b5ar_03_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_55 :
    b5ar_03_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_56 :
    b5ar_03_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_57 :
    b5ar_03_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_58 :
    b5ar_03_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_59 :
    b5ar_03_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_60 :
    b5ar_03_odBoxOk 3
      ⟨163, 164, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_61 :
    b5ar_03_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_62 :
    b5ar_03_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_63 :
    b5ar_03_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_64 :
    b5ar_03_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_65 :
    b5ar_03_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_66 :
    b5ar_03_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_67 :
    b5ar_03_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_68 :
    b5ar_03_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_69 :
    b5ar_03_odBoxOk 3
      ⟨172, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_70 :
    b5ar_03_odBoxOk 3
      ⟨173, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_71 :
    b5ar_03_odBoxOk 3
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_72 :
    b5ar_03_odBoxOk 3
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_73 :
    b5ar_03_odBoxOk 3
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_74 :
    b5ar_03_odBoxOk 3
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_75 :
    b5ar_03_odBoxOk 3
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_76 :
    b5ar_03_odBoxOk 3
      ⟨185, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_77 :
    b5ar_03_odBoxOk 3
      ⟨187, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_78 :
    b5ar_03_odBoxOk 3
      ⟨189, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_79 :
    b5ar_03_odBoxOk 3
      ⟨191, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_80 :
    b5ar_03_odBoxOk 3
      ⟨193, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_81 :
    b5ar_03_odBoxOk 3
      ⟨197, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_82 :
    b5ar_03_odBoxOk 3
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_83 :
    b5ar_03_odBoxOk 3
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_84 :
    b5ar_03_odBoxOk 3
      ⟨209, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_85 :
    b5ar_03_odBoxOk 3
      ⟨213, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_86 :
    b5ar_03_odBoxOk 3
      ⟨217, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_87 :
    b5ar_03_odBoxOk 3
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_88 :
    b5ar_03_odBoxOk 3
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_89 :
    b5ar_03_odBoxOk 3
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_90 :
    b5ar_03_odBoxOk 3
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_91 :
    b5ar_03_odBoxOk 3
      ⟨237, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_92 :
    b5ar_03_odBoxOk 3
      ⟨245, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_93 :
    b5ar_03_odBoxOk 3
      ⟨253, 261, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_94 :
    b5ar_03_odBoxOk 3
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_95 :
    b5ar_03_odBoxOk 3
      ⟨269, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_96 :
    b5ar_03_odBoxOk 3
      ⟨277, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_97 :
    b5ar_03_odBoxOk 3
      ⟨285, 293, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_98 :
    b5ar_03_odBoxOk 3
      ⟨293, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_99 :
    b5ar_03_odBoxOk 3
      ⟨301, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_100 :
    b5ar_03_odBoxOk 3
      ⟨309, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_101 :
    b5ar_03_odBoxOk 3
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_102 :
    b5ar_03_odBoxOk 3
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_103 :
    b5ar_03_odBoxOk 3
      ⟨333, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_104 :
    b5ar_03_odBoxOk 3
      ⟨341, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_105 :
    b5ar_03_odBoxOk 3
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_106 :
    b5ar_03_odBoxOk 3
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_107 :
    b5ar_03_odBoxOk 3
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_108 :
    b5ar_03_odBoxOk 3
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_109 :
    b5ar_03_odBoxOk 3
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_110 :
    b5ar_03_odBoxOk 3
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_111 :
    b5ar_03_odBoxOk 3
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_112 :
    b5ar_03_odBoxOk 3
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_113 :
    b5ar_03_odBoxOk 3
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_114 :
    b5ar_03_odBoxOk 3
      ⟨421, 437, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_115 :
    b5ar_03_odBoxOk 3
      ⟨437, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_116 :
    b5ar_03_odBoxOk 3
      ⟨453, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_117 :
    b5ar_03_odBoxOk 3
      ⟨469, 485, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_118 :
    b5ar_03_odBoxOk 3
      ⟨485, 501, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_119 :
    b5ar_03_odBoxOk 3
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_120 :
    b5ar_03_odBoxOk 3
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_121 :
    b5ar_03_odBoxOk 3
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_122 :
    b5ar_03_odBoxOk 3
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_123 :
    b5ar_03_odBoxOk 3
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_124 :
    b5ar_03_odBoxOk 3
      ⟨581, 613, 32, 30, 14, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_125 :
    b5ar_03_odBoxOk 3
      ⟨613, 645, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_126 :
    b5ar_03_odBoxOk 3
      ⟨645, 677, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_127 :
    b5ar_03_odBoxOk 3
      ⟨677, 709, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_128 :
    b5ar_03_odBoxOk 3
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_129 :
    b5ar_03_odBoxOk 3
      ⟨741, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_130 :
    b5ar_03_odBoxOk 3
      ⟨773, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_131 :
    b5ar_03_odBoxOk 3
      ⟨805, 869, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_132 :
    b5ar_03_odBoxOk 3
      ⟨869, 933, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_133 :
    b5ar_03_odBoxOk 3
      ⟨933, 997, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_134 :
    b5ar_03_odBoxOk 3
      ⟨997, 1061, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_135 :
    b5ar_03_odBoxOk 3
      ⟨1061, 1125, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_136 :
    b5ar_03_odBoxOk 3
      ⟨1125, 1189, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_137 :
    b5ar_03_odBoxOk 3
      ⟨1189, 1253, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_138 :
    b5ar_03_odBoxOk 3
      ⟨1253, 1381, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_139 :
    b5ar_03_odBoxOk 3
      ⟨1381, 1509, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_140 :
    b5ar_03_odBoxOk 3
      ⟨1509, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      326 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      4 1 (b5ar_03_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_59 <|
  hr
private theorem b5ar_03_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      517 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      326 64 (b5ar_03_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_119 <|
  hr
private theorem b5ar_03_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      517 32 b5ar_03_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od3_140 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_03_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 3
      48 1
      4 1 b5ar_03_od3_boxes = true :=
  b5ar_03_od3_ok_s0 <|
  b5ar_03_od3_ok_s1 <|
  b5ar_03_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
