/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00bCore

/-!
# Mixed Odd Chunk 6 for `[0.517175,0.51735]x[1.3992,1.3993]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r5cx_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5cx_00b_od6_0 :
    b6r5cx_00b_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_1 :
    b6r5cx_00b_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_2 :
    b6r5cx_00b_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_3 :
    b6r5cx_00b_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_4 :
    b6r5cx_00b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_5 :
    b6r5cx_00b_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_6 :
    b6r5cx_00b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_7 :
    b6r5cx_00b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_8 :
    b6r5cx_00b_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_9 :
    b6r5cx_00b_odBoxOk 6
      ⟨121, 122, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_10 :
    b6r5cx_00b_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_11 :
    b6r5cx_00b_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_12 :
    b6r5cx_00b_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_13 :
    b6r5cx_00b_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_14 :
    b6r5cx_00b_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_15 :
    b6r5cx_00b_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_16 :
    b6r5cx_00b_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_17 :
    b6r5cx_00b_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_18 :
    b6r5cx_00b_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_19 :
    b6r5cx_00b_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_20 :
    b6r5cx_00b_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_21 :
    b6r5cx_00b_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_22 :
    b6r5cx_00b_odBoxOk 6
      ⟨1014, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_23 :
    b6r5cx_00b_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_24 :
    b6r5cx_00b_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_25 :
    b6r5cx_00b_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_26 :
    b6r5cx_00b_odBoxOk 6
      ⟨1018, 1019, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_27 :
    b6r5cx_00b_odBoxOk 6
      ⟨1019, 1020, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_28 :
    b6r5cx_00b_odBoxOk 6
      ⟨1020, 1021, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_29 :
    b6r5cx_00b_odBoxOk 6
      ⟨1021, 1022, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_30 :
    b6r5cx_00b_odBoxOk 6
      ⟨511, 512, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_31 :
    b6r5cx_00b_odBoxOk 6
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_32 :
    b6r5cx_00b_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_33 :
    b6r5cx_00b_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_34 :
    b6r5cx_00b_odBoxOk 6
      ⟨515, 516, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_35 :
    b6r5cx_00b_odBoxOk 6
      ⟨258, 259, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_36 :
    b6r5cx_00b_odBoxOk 6
      ⟨259, 260, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_37 :
    b6r5cx_00b_odBoxOk 6
      ⟨260, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_38 :
    b6r5cx_00b_odBoxOk 6
      ⟨261, 262, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_39 :
    b6r5cx_00b_odBoxOk 6
      ⟨262, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_40 :
    b6r5cx_00b_odBoxOk 6
      ⟨263, 264, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_41 :
    b6r5cx_00b_odBoxOk 6
      ⟨264, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_42 :
    b6r5cx_00b_odBoxOk 6
      ⟨265, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_43 :
    b6r5cx_00b_odBoxOk 6
      ⟨267, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_44 :
    b6r5cx_00b_odBoxOk 6
      ⟨269, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_45 :
    b6r5cx_00b_odBoxOk 6
      ⟨271, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_46 :
    b6r5cx_00b_odBoxOk 6
      ⟨273, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_47 :
    b6r5cx_00b_odBoxOk 6
      ⟨275, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_48 :
    b6r5cx_00b_odBoxOk 6
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_49 :
    b6r5cx_00b_odBoxOk 6
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_50 :
    b6r5cx_00b_odBoxOk 6
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_51 :
    b6r5cx_00b_odBoxOk 6
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_52 :
    b6r5cx_00b_odBoxOk 6
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_53 :
    b6r5cx_00b_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_54 :
    b6r5cx_00b_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_55 :
    b6r5cx_00b_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_56 :
    b6r5cx_00b_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_57 :
    b6r5cx_00b_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_58 :
    b6r5cx_00b_odBoxOk 6
      ⟨297, 301, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_59 :
    b6r5cx_00b_odBoxOk 6
      ⟨301, 305, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_60 :
    b6r5cx_00b_odBoxOk 6
      ⟨305, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_61 :
    b6r5cx_00b_odBoxOk 6
      ⟨309, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_62 :
    b6r5cx_00b_odBoxOk 6
      ⟨313, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_63 :
    b6r5cx_00b_odBoxOk 6
      ⟨317, 321, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_64 :
    b6r5cx_00b_odBoxOk 6
      ⟨321, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_65 :
    b6r5cx_00b_odBoxOk 6
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_66 :
    b6r5cx_00b_odBoxOk 6
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_67 :
    b6r5cx_00b_odBoxOk 6
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_68 :
    b6r5cx_00b_odBoxOk 6
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_69 :
    b6r5cx_00b_odBoxOk 6
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_70 :
    b6r5cx_00b_odBoxOk 6
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_71 :
    b6r5cx_00b_odBoxOk 6
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_72 :
    b6r5cx_00b_odBoxOk 6
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_73 :
    b6r5cx_00b_odBoxOk 6
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_74 :
    b6r5cx_00b_odBoxOk 6
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_75 :
    b6r5cx_00b_odBoxOk 6
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_76 :
    b6r5cx_00b_odBoxOk 6
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_77 :
    b6r5cx_00b_odBoxOk 6
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_78 :
    b6r5cx_00b_odBoxOk 6
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_79 :
    b6r5cx_00b_odBoxOk 6
      ⟨353, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_80 :
    b6r5cx_00b_odBoxOk 6
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_81 :
    b6r5cx_00b_odBoxOk 6
      ⟨357, 359, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_82 :
    b6r5cx_00b_odBoxOk 6
      ⟨359, 360, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_83 :
    b6r5cx_00b_odBoxOk 6
      ⟨360, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_84 :
    b6r5cx_00b_odBoxOk 6
      ⟨361, 362, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_85 :
    b6r5cx_00b_odBoxOk 6
      ⟨362, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_86 :
    b6r5cx_00b_odBoxOk 6
      ⟨363, 364, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_87 :
    b6r5cx_00b_odBoxOk 6
      ⟨364, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_88 :
    b6r5cx_00b_odBoxOk 6
      ⟨365, 366, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_89 :
    b6r5cx_00b_odBoxOk 6
      ⟨366, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_90 :
    b6r5cx_00b_odBoxOk 6
      ⟨367, 368, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_91 :
    b6r5cx_00b_odBoxOk 6
      ⟨368, 369, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_92 :
    b6r5cx_00b_odBoxOk 6
      ⟨738, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_93 :
    b6r5cx_00b_odBoxOk 6
      ⟨739, 740, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_94 :
    b6r5cx_00b_odBoxOk 6
      ⟨740, 741, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_95 :
    b6r5cx_00b_odBoxOk 6
      ⟨741, 742, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_96 :
    b6r5cx_00b_odBoxOk 6
      ⟨742, 743, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_97 :
    b6r5cx_00b_odBoxOk 6
      ⟨743, 744, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_98 :
    b6r5cx_00b_odBoxOk 6
      ⟨744, 745, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_99 :
    b6r5cx_00b_odBoxOk 6
      ⟨745, 746, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_100 :
    b6r5cx_00b_odBoxOk 6
      ⟨746, 747, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_101 :
    b6r5cx_00b_odBoxOk 6
      ⟨747, 748, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_102 :
    b6r5cx_00b_odBoxOk 6
      ⟨748, 749, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_103 :
    b6r5cx_00b_odBoxOk 6
      ⟨749, 750, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_104 :
    b6r5cx_00b_odBoxOk 6
      ⟨750, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_105 :
    b6r5cx_00b_odBoxOk 6
      ⟨751, 752, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_106 :
    b6r5cx_00b_odBoxOk 6
      ⟨376, 377, 32, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_107 :
    b6r5cx_00b_odBoxOk 6
      ⟨377, 378, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_108 :
    b6r5cx_00b_odBoxOk 6
      ⟨378, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_109 :
    b6r5cx_00b_odBoxOk 6
      ⟨379, 380, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_110 :
    b6r5cx_00b_odBoxOk 6
      ⟨380, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_111 :
    b6r5cx_00b_odBoxOk 6
      ⟨381, 382, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_112 :
    b6r5cx_00b_odBoxOk 6
      ⟨382, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_113 :
    b6r5cx_00b_odBoxOk 6
      ⟨383, 384, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_114 :
    b6r5cx_00b_odBoxOk 6
      ⟨192, 193, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_115 :
    b6r5cx_00b_odBoxOk 6
      ⟨193, 194, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_116 :
    b6r5cx_00b_odBoxOk 6
      ⟨194, 195, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_117 :
    b6r5cx_00b_odBoxOk 6
      ⟨195, 196, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_118 :
    b6r5cx_00b_odBoxOk 6
      ⟨196, 197, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_119 :
    b6r5cx_00b_odBoxOk 6
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_120 :
    b6r5cx_00b_odBoxOk 6
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_121 :
    b6r5cx_00b_odBoxOk 6
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_122 :
    b6r5cx_00b_odBoxOk 6
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_123 :
    b6r5cx_00b_odBoxOk 6
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_124 :
    b6r5cx_00b_odBoxOk 6
      ⟨101, 102, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_125 :
    b6r5cx_00b_odBoxOk 6
      ⟨102, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_126 :
    b6r5cx_00b_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_127 :
    b6r5cx_00b_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_128 :
    b6r5cx_00b_odBoxOk 6
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_129 :
    b6r5cx_00b_odBoxOk 6
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_130 :
    b6r5cx_00b_odBoxOk 6
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_131 :
    b6r5cx_00b_odBoxOk 6
      ⟨108, 109, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_132 :
    b6r5cx_00b_odBoxOk 6
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_133 :
    b6r5cx_00b_odBoxOk 6
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_134 :
    b6r5cx_00b_odBoxOk 6
      ⟨111, 112, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_135 :
    b6r5cx_00b_odBoxOk 6
      ⟨56, 57, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_136 :
    b6r5cx_00b_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_137 :
    b6r5cx_00b_odBoxOk 6
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_138 :
    b6r5cx_00b_odBoxOk 6
      ⟨59, 60, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_139 :
    b6r5cx_00b_odBoxOk 6
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_140 :
    b6r5cx_00b_odBoxOk 6
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_141 :
    b6r5cx_00b_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_142 :
    b6r5cx_00b_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_143 :
    b6r5cx_00b_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_144 :
    b6r5cx_00b_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_145 :
    b6r5cx_00b_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_146 :
    b6r5cx_00b_odBoxOk 6
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_147 :
    b6r5cx_00b_odBoxOk 6
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_148 :
    b6r5cx_00b_odBoxOk 6
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_149 :
    b6r5cx_00b_odBoxOk 6
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_150 :
    b6r5cx_00b_odBoxOk 6
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_151 :
    b6r5cx_00b_odBoxOk 6
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_152 :
    b6r5cx_00b_odBoxOk 6
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_153 :
    b6r5cx_00b_odBoxOk 6
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_154 :
    b6r5cx_00b_odBoxOk 6
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_155 :
    b6r5cx_00b_odBoxOk 6
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_156 :
    b6r5cx_00b_odBoxOk 6
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_157 :
    b6r5cx_00b_odBoxOk 6
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_158 :
    b6r5cx_00b_odBoxOk 6
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_159 :
    b6r5cx_00b_odBoxOk 6
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_160 :
    b6r5cx_00b_odBoxOk 6
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_161 :
    b6r5cx_00b_odBoxOk 6
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_162 :
    b6r5cx_00b_odBoxOk 6
      ⟨97, 99, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_163 :
    b6r5cx_00b_odBoxOk 6
      ⟨99, 103, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_164 :
    b6r5cx_00b_odBoxOk 6
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_165 :
    b6r5cx_00b_odBoxOk 6
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_166 :
    b6r5cx_00b_odBoxOk 6
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_167 :
    b6r5cx_00b_odBoxOk 6
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_168 :
    b6r5cx_00b_odBoxOk 6
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_169 :
    b6r5cx_00b_odBoxOk 6
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_170 :
    b6r5cx_00b_odBoxOk 6
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_171 :
    b6r5cx_00b_odBoxOk 6
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_172 :
    b6r5cx_00b_odBoxOk 6
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_173 :
    b6r5cx_00b_odBoxOk 6
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_174 :
    b6r5cx_00b_odBoxOk 6
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_175 :
    b6r5cx_00b_odBoxOk 6
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_176 :
    b6r5cx_00b_odBoxOk 6
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_177 :
    b6r5cx_00b_odBoxOk 6
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_178 :
    b6r5cx_00b_odBoxOk 6
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_179 :
    b6r5cx_00b_odBoxOk 6
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_180 :
    b6r5cx_00b_odBoxOk 6
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_181 :
    b6r5cx_00b_odBoxOk 6
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_182 :
    b6r5cx_00b_odBoxOk 6
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_183 :
    b6r5cx_00b_odBoxOk 6
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      305 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      7 1 (b6r5cx_00b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_59 <|
  hr
private theorem b6r5cx_00b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      198 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      305 32 (b6r5cx_00b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_119 <|
  hr
private theorem b6r5cx_00b_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      167 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      198 16 (b6r5cx_00b_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_179 <|
  hr
private theorem b6r5cx_00b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      167 4 b6r5cx_00b_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od6_183 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5cx_00b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 6
      48 1
      7 1 b6r5cx_00b_od6_boxes = true :=
  b6r5cx_00b_od6_ok_s0 <|
  b6r5cx_00b_od6_ok_s1 <|
  b6r5cx_00b_od6_ok_s2 <|
  b6r5cx_00b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
