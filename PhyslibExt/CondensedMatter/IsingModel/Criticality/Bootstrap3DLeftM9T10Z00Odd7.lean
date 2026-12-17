/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Z00Core

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t10z_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10z_00_od7_0 :
    m9t10z_00_odBoxOk 7
      ⟨256, 257, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_1 :
    m9t10z_00_odBoxOk 7
      ⟨257, 258, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_2 :
    m9t10z_00_odBoxOk 7
      ⟨258, 259, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_3 :
    m9t10z_00_odBoxOk 7
      ⟨259, 260, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_4 :
    m9t10z_00_odBoxOk 7
      ⟨260, 261, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_5 :
    m9t10z_00_odBoxOk 7
      ⟨261, 262, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_6 :
    m9t10z_00_odBoxOk 7
      ⟨262, 263, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_7 :
    m9t10z_00_odBoxOk 7
      ⟨263, 264, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_8 :
    m9t10z_00_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_9 :
    m9t10z_00_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_10 :
    m9t10z_00_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_11 :
    m9t10z_00_odBoxOk 7
      ⟨267, 268, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_12 :
    m9t10z_00_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_13 :
    m9t10z_00_odBoxOk 7
      ⟨269, 270, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_14 :
    m9t10z_00_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_15 :
    m9t10z_00_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_16 :
    m9t10z_00_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_17 :
    m9t10z_00_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_18 :
    m9t10z_00_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_19 :
    m9t10z_00_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_20 :
    m9t10z_00_odBoxOk 7
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_21 :
    m9t10z_00_odBoxOk 7
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_22 :
    m9t10z_00_odBoxOk 7
      ⟨278, 279, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_23 :
    m9t10z_00_odBoxOk 7
      ⟨279, 280, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_24 :
    m9t10z_00_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_25 :
    m9t10z_00_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_26 :
    m9t10z_00_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_27 :
    m9t10z_00_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_28 :
    m9t10z_00_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_29 :
    m9t10z_00_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_30 :
    m9t10z_00_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_31 :
    m9t10z_00_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_32 :
    m9t10z_00_odBoxOk 7
      ⟨568, 569, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_33 :
    m9t10z_00_odBoxOk 7
      ⟨1138, 1139, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_34 :
    m9t10z_00_odBoxOk 7
      ⟨1139, 1140, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_35 :
    m9t10z_00_odBoxOk 7
      ⟨1140, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_36 :
    m9t10z_00_odBoxOk 7
      ⟨1141, 1142, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_37 :
    m9t10z_00_odBoxOk 7
      ⟨1142, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_38 :
    m9t10z_00_odBoxOk 7
      ⟨1143, 1144, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_39 :
    m9t10z_00_odBoxOk 7
      ⟨572, 573, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_40 :
    m9t10z_00_odBoxOk 7
      ⟨573, 574, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_41 :
    m9t10z_00_odBoxOk 7
      ⟨574, 575, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_42 :
    m9t10z_00_odBoxOk 7
      ⟨575, 576, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_43 :
    m9t10z_00_odBoxOk 7
      ⟨576, 577, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_44 :
    m9t10z_00_odBoxOk 7
      ⟨577, 578, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_45 :
    m9t10z_00_odBoxOk 7
      ⟨578, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_46 :
    m9t10z_00_odBoxOk 7
      ⟨579, 580, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_47 :
    m9t10z_00_odBoxOk 7
      ⟨290, 291, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_48 :
    m9t10z_00_odBoxOk 7
      ⟨291, 292, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_49 :
    m9t10z_00_odBoxOk 7
      ⟨292, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_50 :
    m9t10z_00_odBoxOk 7
      ⟨293, 294, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_51 :
    m9t10z_00_odBoxOk 7
      ⟨294, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_52 :
    m9t10z_00_odBoxOk 7
      ⟨295, 296, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_53 :
    m9t10z_00_odBoxOk 7
      ⟨296, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_54 :
    m9t10z_00_odBoxOk 7
      ⟨297, 298, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_55 :
    m9t10z_00_odBoxOk 7
      ⟨149, 150, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_56 :
    m9t10z_00_odBoxOk 7
      ⟨150, 151, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_57 :
    m9t10z_00_odBoxOk 7
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_58 :
    m9t10z_00_odBoxOk 7
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_59 :
    m9t10z_00_odBoxOk 7
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_60 :
    m9t10z_00_odBoxOk 7
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_61 :
    m9t10z_00_odBoxOk 7
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_62 :
    m9t10z_00_odBoxOk 7
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_63 :
    m9t10z_00_odBoxOk 7
      ⟨157, 158, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_64 :
    m9t10z_00_odBoxOk 7
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_65 :
    m9t10z_00_odBoxOk 7
      ⟨159, 161, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_66 :
    m9t10z_00_odBoxOk 7
      ⟨161, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_67 :
    m9t10z_00_odBoxOk 7
      ⟨163, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_68 :
    m9t10z_00_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_69 :
    m9t10z_00_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_70 :
    m9t10z_00_odBoxOk 7
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_71 :
    m9t10z_00_odBoxOk 7
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_72 :
    m9t10z_00_odBoxOk 7
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_73 :
    m9t10z_00_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_74 :
    m9t10z_00_odBoxOk 7
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_75 :
    m9t10z_00_odBoxOk 7
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_76 :
    m9t10z_00_odBoxOk 7
      ⟨181, 183, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_77 :
    m9t10z_00_odBoxOk 7
      ⟨183, 185, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_78 :
    m9t10z_00_odBoxOk 7
      ⟨185, 189, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_79 :
    m9t10z_00_odBoxOk 7
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_80 :
    m9t10z_00_odBoxOk 7
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_81 :
    m9t10z_00_odBoxOk 7
      ⟨197, 201, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_82 :
    m9t10z_00_odBoxOk 7
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_83 :
    m9t10z_00_odBoxOk 7
      ⟨205, 209, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_84 :
    m9t10z_00_odBoxOk 7
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_85 :
    m9t10z_00_odBoxOk 7
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_86 :
    m9t10z_00_odBoxOk 7
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_87 :
    m9t10z_00_odBoxOk 7
      ⟨221, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_88 :
    m9t10z_00_odBoxOk 7
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_89 :
    m9t10z_00_odBoxOk 7
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_90 :
    m9t10z_00_odBoxOk 7
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_91 :
    m9t10z_00_odBoxOk 7
      ⟨237, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_92 :
    m9t10z_00_odBoxOk 7
      ⟨241, 245, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_93 :
    m9t10z_00_odBoxOk 7
      ⟨245, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_94 :
    m9t10z_00_odBoxOk 7
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_95 :
    m9t10z_00_odBoxOk 7
      ⟨253, 261, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_96 :
    m9t10z_00_odBoxOk 7
      ⟨261, 269, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_97 :
    m9t10z_00_odBoxOk 7
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_98 :
    m9t10z_00_odBoxOk 7
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_99 :
    m9t10z_00_odBoxOk 7
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_100 :
    m9t10z_00_odBoxOk 7
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_101 :
    m9t10z_00_odBoxOk 7
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_102 :
    m9t10z_00_odBoxOk 7
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_103 :
    m9t10z_00_odBoxOk 7
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_104 :
    m9t10z_00_odBoxOk 7
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_105 :
    m9t10z_00_odBoxOk 7
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_106 :
    m9t10z_00_odBoxOk 7
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_107 :
    m9t10z_00_odBoxOk 7
      ⟨349, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_108 :
    m9t10z_00_odBoxOk 7
      ⟨357, 365, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_109 :
    m9t10z_00_odBoxOk 7
      ⟨365, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_110 :
    m9t10z_00_odBoxOk 7
      ⟨373, 389, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_111 :
    m9t10z_00_odBoxOk 7
      ⟨389, 405, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_112 :
    m9t10z_00_odBoxOk 7
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_113 :
    m9t10z_00_odBoxOk 7
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_114 :
    m9t10z_00_odBoxOk 7
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_115 :
    m9t10z_00_odBoxOk 7
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_116 :
    m9t10z_00_odBoxOk 7
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_117 :
    m9t10z_00_odBoxOk 7
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_118 :
    m9t10z_00_odBoxOk 7
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_119 :
    m9t10z_00_odBoxOk 7
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_120 :
    m9t10z_00_odBoxOk 7
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_121 :
    m9t10z_00_odBoxOk 7
      ⟨549, 565, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_122 :
    m9t10z_00_odBoxOk 7
      ⟨565, 581, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_123 :
    m9t10z_00_odBoxOk 7
      ⟨581, 597, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_124 :
    m9t10z_00_odBoxOk 7
      ⟨597, 629, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_125 :
    m9t10z_00_odBoxOk 7
      ⟨629, 661, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_126 :
    m9t10z_00_odBoxOk 7
      ⟨661, 693, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_127 :
    m9t10z_00_odBoxOk 7
      ⟨693, 725, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_128 :
    m9t10z_00_odBoxOk 7
      ⟨1450, 1493, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_129 :
    m9t10z_00_odBoxOk 7
      ⟨1493, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      154 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      8 1 (m9t10z_00_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_59 <|
  hr
private theorem m9t10z_00_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      533 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      154 16 (m9t10z_00_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_119 <|
  hr
private theorem m9t10z_00_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      533 16 m9t10z_00_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od7_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10z_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 7
      48 1
      8 1 m9t10z_00_od7_boxes = true :=
  m9t10z_00_od7_ok_s0 <|
  m9t10z_00_od7_ok_s1 <|
  m9t10z_00_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
