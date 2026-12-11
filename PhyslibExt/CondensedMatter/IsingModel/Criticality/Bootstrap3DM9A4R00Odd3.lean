/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od3_0 :
    m9a4r_00_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_1 :
    m9a4r_00_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_2 :
    m9a4r_00_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_3 :
    m9a4r_00_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_4 :
    m9a4r_00_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_5 :
    m9a4r_00_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_6 :
    m9a4r_00_odBoxOk 3
      ⟨134, 135, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_7 :
    m9a4r_00_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_8 :
    m9a4r_00_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_9 :
    m9a4r_00_odBoxOk 3
      ⟨272, 273, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_10 :
    m9a4r_00_odBoxOk 3
      ⟨273, 274, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_11 :
    m9a4r_00_odBoxOk 3
      ⟨274, 275, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_12 :
    m9a4r_00_odBoxOk 3
      ⟨275, 276, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_13 :
    m9a4r_00_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_14 :
    m9a4r_00_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_15 :
    m9a4r_00_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_16 :
    m9a4r_00_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_17 :
    m9a4r_00_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_18 :
    m9a4r_00_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_19 :
    m9a4r_00_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_20 :
    m9a4r_00_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_21 :
    m9a4r_00_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_22 :
    m9a4r_00_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_23 :
    m9a4r_00_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_24 :
    m9a4r_00_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_25 :
    m9a4r_00_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_26 :
    m9a4r_00_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_27 :
    m9a4r_00_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_28 :
    m9a4r_00_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_29 :
    m9a4r_00_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_30 :
    m9a4r_00_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_31 :
    m9a4r_00_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_32 :
    m9a4r_00_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_33 :
    m9a4r_00_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_34 :
    m9a4r_00_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_35 :
    m9a4r_00_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_36 :
    m9a4r_00_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_37 :
    m9a4r_00_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_38 :
    m9a4r_00_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_39 :
    m9a4r_00_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_40 :
    m9a4r_00_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_41 :
    m9a4r_00_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_42 :
    m9a4r_00_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_43 :
    m9a4r_00_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_44 :
    m9a4r_00_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_45 :
    m9a4r_00_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_46 :
    m9a4r_00_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_47 :
    m9a4r_00_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_48 :
    m9a4r_00_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_49 :
    m9a4r_00_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_50 :
    m9a4r_00_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_51 :
    m9a4r_00_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_52 :
    m9a4r_00_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_53 :
    m9a4r_00_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_54 :
    m9a4r_00_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_55 :
    m9a4r_00_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_56 :
    m9a4r_00_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_57 :
    m9a4r_00_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_58 :
    m9a4r_00_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_59 :
    m9a4r_00_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_60 :
    m9a4r_00_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_61 :
    m9a4r_00_odBoxOk 3
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_62 :
    m9a4r_00_odBoxOk 3
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_63 :
    m9a4r_00_odBoxOk 3
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_64 :
    m9a4r_00_odBoxOk 3
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_65 :
    m9a4r_00_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_66 :
    m9a4r_00_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_67 :
    m9a4r_00_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_68 :
    m9a4r_00_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_69 :
    m9a4r_00_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_70 :
    m9a4r_00_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_71 :
    m9a4r_00_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_72 :
    m9a4r_00_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_73 :
    m9a4r_00_odBoxOk 3
      ⟨336, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_74 :
    m9a4r_00_odBoxOk 3
      ⟨337, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_75 :
    m9a4r_00_odBoxOk 3
      ⟨339, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_76 :
    m9a4r_00_odBoxOk 3
      ⟨341, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_77 :
    m9a4r_00_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_78 :
    m9a4r_00_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_79 :
    m9a4r_00_odBoxOk 3
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_80 :
    m9a4r_00_odBoxOk 3
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_81 :
    m9a4r_00_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_82 :
    m9a4r_00_odBoxOk 3
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_83 :
    m9a4r_00_odBoxOk 3
      ⟨355, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_84 :
    m9a4r_00_odBoxOk 3
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_85 :
    m9a4r_00_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_86 :
    m9a4r_00_odBoxOk 3
      ⟨367, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_87 :
    m9a4r_00_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_88 :
    m9a4r_00_odBoxOk 3
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_89 :
    m9a4r_00_odBoxOk 3
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_90 :
    m9a4r_00_odBoxOk 3
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_91 :
    m9a4r_00_odBoxOk 3
      ⟨387, 391, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_92 :
    m9a4r_00_odBoxOk 3
      ⟨391, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_93 :
    m9a4r_00_odBoxOk 3
      ⟨395, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_94 :
    m9a4r_00_odBoxOk 3
      ⟨403, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_95 :
    m9a4r_00_odBoxOk 3
      ⟨411, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_96 :
    m9a4r_00_odBoxOk 3
      ⟨419, 427, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_97 :
    m9a4r_00_odBoxOk 3
      ⟨427, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_98 :
    m9a4r_00_odBoxOk 3
      ⟨435, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_99 :
    m9a4r_00_odBoxOk 3
      ⟨443, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_100 :
    m9a4r_00_odBoxOk 3
      ⟨451, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_101 :
    m9a4r_00_odBoxOk 3
      ⟨459, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_102 :
    m9a4r_00_odBoxOk 3
      ⟨467, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_103 :
    m9a4r_00_odBoxOk 3
      ⟨475, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_104 :
    m9a4r_00_odBoxOk 3
      ⟨483, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_105 :
    m9a4r_00_odBoxOk 3
      ⟨491, 499, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_106 :
    m9a4r_00_odBoxOk 3
      ⟨499, 515, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_107 :
    m9a4r_00_odBoxOk 3
      ⟨515, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_108 :
    m9a4r_00_odBoxOk 3
      ⟨531, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_109 :
    m9a4r_00_odBoxOk 3
      ⟨547, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_110 :
    m9a4r_00_odBoxOk 3
      ⟨563, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_111 :
    m9a4r_00_odBoxOk 3
      ⟨579, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_112 :
    m9a4r_00_odBoxOk 3
      ⟨595, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_113 :
    m9a4r_00_odBoxOk 3
      ⟨611, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_114 :
    m9a4r_00_odBoxOk 3
      ⟨627, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_115 :
    m9a4r_00_odBoxOk 3
      ⟨643, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_116 :
    m9a4r_00_odBoxOk 3
      ⟨659, 675, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_117 :
    m9a4r_00_odBoxOk 3
      ⟨675, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_118 :
    m9a4r_00_odBoxOk 3
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_119 :
    m9a4r_00_odBoxOk 3
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_120 :
    m9a4r_00_odBoxOk 3
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_121 :
    m9a4r_00_odBoxOk 3
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_122 :
    m9a4r_00_odBoxOk 3
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_123 :
    m9a4r_00_odBoxOk 3
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_124 :
    m9a4r_00_odBoxOk 3
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_125 :
    m9a4r_00_odBoxOk 3
      ⟨803, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_126 :
    m9a4r_00_odBoxOk 3
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_127 :
    m9a4r_00_odBoxOk 3
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_128 :
    m9a4r_00_odBoxOk 3
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_129 :
    m9a4r_00_odBoxOk 3
      ⟨867, 899, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_130 :
    m9a4r_00_odBoxOk 3
      ⟨899, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_131 :
    m9a4r_00_odBoxOk 3
      ⟨931, 963, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_132 :
    m9a4r_00_odBoxOk 3
      ⟨963, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_133 :
    m9a4r_00_odBoxOk 3
      ⟨995, 1027, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_134 :
    m9a4r_00_odBoxOk 3
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_135 :
    m9a4r_00_odBoxOk 3
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_136 :
    m9a4r_00_odBoxOk 3
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_137 :
    m9a4r_00_odBoxOk 3
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_138 :
    m9a4r_00_odBoxOk 3
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_139 :
    m9a4r_00_odBoxOk 3
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_140 :
    m9a4r_00_odBoxOk 3
      ⟨1219, 1283, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_141 :
    m9a4r_00_odBoxOk 3
      ⟨1283, 1347, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_142 :
    m9a4r_00_odBoxOk 3
      ⟨1347, 1411, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_143 :
    m9a4r_00_odBoxOk 3
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_144 :
    m9a4r_00_odBoxOk 3
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_145 :
    m9a4r_00_odBoxOk 3
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_146 :
    m9a4r_00_odBoxOk 3
      ⟨1603, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_147 :
    m9a4r_00_odBoxOk 3
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_148 :
    m9a4r_00_odBoxOk 3
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_149 :
    m9a4r_00_odBoxOk 3
      ⟨1795, 1923, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_150 :
    m9a4r_00_odBoxOk 3
      ⟨1923, 2051, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_151 :
    m9a4r_00_odBoxOk 3
      ⟨2051, 2179, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_152 :
    m9a4r_00_odBoxOk 3
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_153 :
    m9a4r_00_odBoxOk 3
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_154 :
    m9a4r_00_odBoxOk 3
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_155 :
    m9a4r_00_odBoxOk 3
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_156 :
    m9a4r_00_odBoxOk 3
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_157 :
    m9a4r_00_odBoxOk 3
      ⟨5638, 5891, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_158 :
    m9a4r_00_odBoxOk 3
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      323 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      4 1 (m9a4r_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_59 <|
  hr
private theorem m9a4r_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      723 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      323 64 (m9a4r_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_119 <|
  hr
private theorem m9a4r_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      723 64 m9a4r_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od3_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 3
      48 1
      4 1 m9a4r_00_od3_boxes = true :=
  m9a4r_00_od3_ok_s0 <|
  m9a4r_00_od3_ok_s1 <|
  m9a4r_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
