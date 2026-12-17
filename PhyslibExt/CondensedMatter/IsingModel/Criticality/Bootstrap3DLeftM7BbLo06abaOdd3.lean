/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.335,1.335938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bblo_06aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06aba_od3_0 :
    m7bblo_06aba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_1 :
    m7bblo_06aba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_2 :
    m7bblo_06aba_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_3 :
    m7bblo_06aba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_4 :
    m7bblo_06aba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_5 :
    m7bblo_06aba_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_6 :
    m7bblo_06aba_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_7 :
    m7bblo_06aba_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_8 :
    m7bblo_06aba_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_9 :
    m7bblo_06aba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_10 :
    m7bblo_06aba_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_11 :
    m7bblo_06aba_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_12 :
    m7bblo_06aba_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_13 :
    m7bblo_06aba_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_14 :
    m7bblo_06aba_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_15 :
    m7bblo_06aba_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_16 :
    m7bblo_06aba_odBoxOk 3
      ⟨560, 561, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_17 :
    m7bblo_06aba_odBoxOk 3
      ⟨561, 562, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_18 :
    m7bblo_06aba_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_19 :
    m7bblo_06aba_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_20 :
    m7bblo_06aba_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_21 :
    m7bblo_06aba_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_22 :
    m7bblo_06aba_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_23 :
    m7bblo_06aba_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_24 :
    m7bblo_06aba_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_25 :
    m7bblo_06aba_odBoxOk 3
      ⟨569, 571, 128, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_26 :
    m7bblo_06aba_odBoxOk 3
      ⟨571, 573, 128, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_27 :
    m7bblo_06aba_odBoxOk 3
      ⟨573, 575, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_28 :
    m7bblo_06aba_odBoxOk 3
      ⟨575, 577, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_29 :
    m7bblo_06aba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_30 :
    m7bblo_06aba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_31 :
    m7bblo_06aba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_32 :
    m7bblo_06aba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_33 :
    m7bblo_06aba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_34 :
    m7bblo_06aba_odBoxOk 3
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_35 :
    m7bblo_06aba_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_36 :
    m7bblo_06aba_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_37 :
    m7bblo_06aba_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_38 :
    m7bblo_06aba_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_39 :
    m7bblo_06aba_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_40 :
    m7bblo_06aba_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_41 :
    m7bblo_06aba_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_42 :
    m7bblo_06aba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_43 :
    m7bblo_06aba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_44 :
    m7bblo_06aba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_45 :
    m7bblo_06aba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_46 :
    m7bblo_06aba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_47 :
    m7bblo_06aba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_48 :
    m7bblo_06aba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_49 :
    m7bblo_06aba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_50 :
    m7bblo_06aba_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_51 :
    m7bblo_06aba_odBoxOk 3
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_52 :
    m7bblo_06aba_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_53 :
    m7bblo_06aba_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_54 :
    m7bblo_06aba_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_55 :
    m7bblo_06aba_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_56 :
    m7bblo_06aba_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_57 :
    m7bblo_06aba_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_58 :
    m7bblo_06aba_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_59 :
    m7bblo_06aba_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_60 :
    m7bblo_06aba_odBoxOk 3
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_61 :
    m7bblo_06aba_odBoxOk 3
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_62 :
    m7bblo_06aba_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_63 :
    m7bblo_06aba_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_64 :
    m7bblo_06aba_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_65 :
    m7bblo_06aba_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_66 :
    m7bblo_06aba_odBoxOk 3
      ⟨339, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_67 :
    m7bblo_06aba_odBoxOk 3
      ⟨343, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_68 :
    m7bblo_06aba_odBoxOk 3
      ⟨347, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_69 :
    m7bblo_06aba_odBoxOk 3
      ⟨351, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_70 :
    m7bblo_06aba_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_71 :
    m7bblo_06aba_odBoxOk 3
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_72 :
    m7bblo_06aba_odBoxOk 3
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_73 :
    m7bblo_06aba_odBoxOk 3
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_74 :
    m7bblo_06aba_odBoxOk 3
      ⟨371, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_75 :
    m7bblo_06aba_odBoxOk 3
      ⟨379, 387, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_76 :
    m7bblo_06aba_odBoxOk 3
      ⟨387, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_77 :
    m7bblo_06aba_odBoxOk 3
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_78 :
    m7bblo_06aba_odBoxOk 3
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_79 :
    m7bblo_06aba_odBoxOk 3
      ⟨411, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_80 :
    m7bblo_06aba_odBoxOk 3
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_81 :
    m7bblo_06aba_odBoxOk 3
      ⟨427, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_82 :
    m7bblo_06aba_odBoxOk 3
      ⟨443, 459, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_83 :
    m7bblo_06aba_odBoxOk 3
      ⟨459, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_84 :
    m7bblo_06aba_odBoxOk 3
      ⟨475, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_85 :
    m7bblo_06aba_odBoxOk 3
      ⟨491, 507, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_86 :
    m7bblo_06aba_odBoxOk 3
      ⟨507, 523, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_87 :
    m7bblo_06aba_odBoxOk 3
      ⟨523, 539, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_88 :
    m7bblo_06aba_odBoxOk 3
      ⟨539, 555, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_89 :
    m7bblo_06aba_odBoxOk 3
      ⟨555, 587, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_90 :
    m7bblo_06aba_odBoxOk 3
      ⟨587, 619, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_91 :
    m7bblo_06aba_odBoxOk 3
      ⟨619, 651, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_92 :
    m7bblo_06aba_odBoxOk 3
      ⟨651, 683, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_93 :
    m7bblo_06aba_odBoxOk 3
      ⟨683, 715, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_94 :
    m7bblo_06aba_odBoxOk 3
      ⟨715, 747, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_95 :
    m7bblo_06aba_odBoxOk 3
      ⟨747, 779, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_96 :
    m7bblo_06aba_odBoxOk 3
      ⟨779, 811, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_97 :
    m7bblo_06aba_odBoxOk 3
      ⟨811, 875, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_98 :
    m7bblo_06aba_odBoxOk 3
      ⟨875, 939, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_99 :
    m7bblo_06aba_odBoxOk 3
      ⟨939, 1003, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_100 :
    m7bblo_06aba_odBoxOk 3
      ⟨1003, 1067, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_101 :
    m7bblo_06aba_odBoxOk 3
      ⟨1067, 1131, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_102 :
    m7bblo_06aba_odBoxOk 3
      ⟨1131, 1195, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_103 :
    m7bblo_06aba_odBoxOk 3
      ⟨1195, 1259, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_104 :
    m7bblo_06aba_odBoxOk 3
      ⟨1259, 1323, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_105 :
    m7bblo_06aba_odBoxOk 3
      ⟨1323, 1451, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_106 :
    m7bblo_06aba_odBoxOk 3
      ⟨1451, 1579, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_107 :
    m7bblo_06aba_odBoxOk 3
      ⟨1579, 1707, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_108 :
    m7bblo_06aba_odBoxOk 3
      ⟨1707, 1835, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_109 :
    m7bblo_06aba_odBoxOk 3
      ⟨1835, 1963, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_110 :
    m7bblo_06aba_odBoxOk 3
      ⟨1963, 2091, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_111 :
    m7bblo_06aba_odBoxOk 3
      ⟨2091, 2219, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_112 :
    m7bblo_06aba_odBoxOk 3
      ⟨2219, 2347, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_113 :
    m7bblo_06aba_odBoxOk 3
      ⟨2347, 2603, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_114 :
    m7bblo_06aba_odBoxOk 3
      ⟨2603, 2859, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_115 :
    m7bblo_06aba_odBoxOk 3
      ⟨2859, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 3
      48 1
      327 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 3
      48 1
      4 1 (m7bblo_06aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_59 <|
  hr
private theorem m7bblo_06aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 3
      48 1
      327 64 m7bblo_06aba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06aba_od3_115 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06aba_pPos m7bblo_06aba_pNeg m7bblo_06aba_pPosCol m7bblo_06aba_pNegCol
      8228 8240 21360 21375 16000 3
      48 1
      4 1 m7bblo_06aba_od3_boxes = true :=
  m7bblo_06aba_od3_ok_s0 <|
  m7bblo_06aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
