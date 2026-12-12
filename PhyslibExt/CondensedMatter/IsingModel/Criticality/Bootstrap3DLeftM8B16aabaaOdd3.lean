/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od3_0 :
    m8b_16aabaa_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_1 :
    m8b_16aabaa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_2 :
    m8b_16aabaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_3 :
    m8b_16aabaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_4 :
    m8b_16aabaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_5 :
    m8b_16aabaa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_6 :
    m8b_16aabaa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_7 :
    m8b_16aabaa_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_8 :
    m8b_16aabaa_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_9 :
    m8b_16aabaa_odBoxOk 3
      ⟨274, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_10 :
    m8b_16aabaa_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_11 :
    m8b_16aabaa_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_12 :
    m8b_16aabaa_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_13 :
    m8b_16aabaa_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_14 :
    m8b_16aabaa_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_15 :
    m8b_16aabaa_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_16 :
    m8b_16aabaa_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_17 :
    m8b_16aabaa_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_18 :
    m8b_16aabaa_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_19 :
    m8b_16aabaa_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_20 :
    m8b_16aabaa_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_21 :
    m8b_16aabaa_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_22 :
    m8b_16aabaa_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_23 :
    m8b_16aabaa_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_24 :
    m8b_16aabaa_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_25 :
    m8b_16aabaa_odBoxOk 3
      ⟨571, 572, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_26 :
    m8b_16aabaa_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_27 :
    m8b_16aabaa_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_28 :
    m8b_16aabaa_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_29 :
    m8b_16aabaa_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_30 :
    m8b_16aabaa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_31 :
    m8b_16aabaa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_32 :
    m8b_16aabaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_33 :
    m8b_16aabaa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_34 :
    m8b_16aabaa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_35 :
    m8b_16aabaa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_36 :
    m8b_16aabaa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_37 :
    m8b_16aabaa_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_38 :
    m8b_16aabaa_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_39 :
    m8b_16aabaa_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_40 :
    m8b_16aabaa_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_41 :
    m8b_16aabaa_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_42 :
    m8b_16aabaa_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_43 :
    m8b_16aabaa_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_44 :
    m8b_16aabaa_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_45 :
    m8b_16aabaa_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_46 :
    m8b_16aabaa_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_47 :
    m8b_16aabaa_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_48 :
    m8b_16aabaa_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_49 :
    m8b_16aabaa_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_50 :
    m8b_16aabaa_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_51 :
    m8b_16aabaa_odBoxOk 3
      ⟨305, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_52 :
    m8b_16aabaa_odBoxOk 3
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_53 :
    m8b_16aabaa_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_54 :
    m8b_16aabaa_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_55 :
    m8b_16aabaa_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_56 :
    m8b_16aabaa_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_57 :
    m8b_16aabaa_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_58 :
    m8b_16aabaa_odBoxOk 3
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_59 :
    m8b_16aabaa_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_60 :
    m8b_16aabaa_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_61 :
    m8b_16aabaa_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_62 :
    m8b_16aabaa_odBoxOk 3
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_63 :
    m8b_16aabaa_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_64 :
    m8b_16aabaa_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_65 :
    m8b_16aabaa_odBoxOk 3
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_66 :
    m8b_16aabaa_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_67 :
    m8b_16aabaa_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_68 :
    m8b_16aabaa_odBoxOk 3
      ⟨339, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_69 :
    m8b_16aabaa_odBoxOk 3
      ⟨343, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_70 :
    m8b_16aabaa_odBoxOk 3
      ⟨347, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_71 :
    m8b_16aabaa_odBoxOk 3
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_72 :
    m8b_16aabaa_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_73 :
    m8b_16aabaa_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_74 :
    m8b_16aabaa_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_75 :
    m8b_16aabaa_odBoxOk 3
      ⟨367, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_76 :
    m8b_16aabaa_odBoxOk 3
      ⟨371, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_77 :
    m8b_16aabaa_odBoxOk 3
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_78 :
    m8b_16aabaa_odBoxOk 3
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_79 :
    m8b_16aabaa_odBoxOk 3
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_80 :
    m8b_16aabaa_odBoxOk 3
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_81 :
    m8b_16aabaa_odBoxOk 3
      ⟨391, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_82 :
    m8b_16aabaa_odBoxOk 3
      ⟨395, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_83 :
    m8b_16aabaa_odBoxOk 3
      ⟨399, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_84 :
    m8b_16aabaa_odBoxOk 3
      ⟨403, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_85 :
    m8b_16aabaa_odBoxOk 3
      ⟨407, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_86 :
    m8b_16aabaa_odBoxOk 3
      ⟨415, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_87 :
    m8b_16aabaa_odBoxOk 3
      ⟨423, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_88 :
    m8b_16aabaa_odBoxOk 3
      ⟨431, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_89 :
    m8b_16aabaa_odBoxOk 3
      ⟨439, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_90 :
    m8b_16aabaa_odBoxOk 3
      ⟨447, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_91 :
    m8b_16aabaa_odBoxOk 3
      ⟨455, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_92 :
    m8b_16aabaa_odBoxOk 3
      ⟨463, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_93 :
    m8b_16aabaa_odBoxOk 3
      ⟨471, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_94 :
    m8b_16aabaa_odBoxOk 3
      ⟨479, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_95 :
    m8b_16aabaa_odBoxOk 3
      ⟨487, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_96 :
    m8b_16aabaa_odBoxOk 3
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_97 :
    m8b_16aabaa_odBoxOk 3
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_98 :
    m8b_16aabaa_odBoxOk 3
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_99 :
    m8b_16aabaa_odBoxOk 3
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_100 :
    m8b_16aabaa_odBoxOk 3
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_101 :
    m8b_16aabaa_odBoxOk 3
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_102 :
    m8b_16aabaa_odBoxOk 3
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_103 :
    m8b_16aabaa_odBoxOk 3
      ⟨551, 559, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_104 :
    m8b_16aabaa_odBoxOk 3
      ⟨559, 567, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_105 :
    m8b_16aabaa_odBoxOk 3
      ⟨567, 575, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_106 :
    m8b_16aabaa_odBoxOk 3
      ⟨575, 583, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_107 :
    m8b_16aabaa_odBoxOk 3
      ⟨583, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_108 :
    m8b_16aabaa_odBoxOk 3
      ⟨599, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_109 :
    m8b_16aabaa_odBoxOk 3
      ⟨615, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_110 :
    m8b_16aabaa_odBoxOk 3
      ⟨631, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_111 :
    m8b_16aabaa_odBoxOk 3
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_112 :
    m8b_16aabaa_odBoxOk 3
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_113 :
    m8b_16aabaa_odBoxOk 3
      ⟨679, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_114 :
    m8b_16aabaa_odBoxOk 3
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_115 :
    m8b_16aabaa_odBoxOk 3
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_116 :
    m8b_16aabaa_odBoxOk 3
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_117 :
    m8b_16aabaa_odBoxOk 3
      ⟨743, 759, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_118 :
    m8b_16aabaa_odBoxOk 3
      ⟨759, 775, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_119 :
    m8b_16aabaa_odBoxOk 3
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_120 :
    m8b_16aabaa_odBoxOk 3
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_121 :
    m8b_16aabaa_odBoxOk 3
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_122 :
    m8b_16aabaa_odBoxOk 3
      ⟨823, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_123 :
    m8b_16aabaa_odBoxOk 3
      ⟨839, 871, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_124 :
    m8b_16aabaa_odBoxOk 3
      ⟨871, 903, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_125 :
    m8b_16aabaa_odBoxOk 3
      ⟨903, 935, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_126 :
    m8b_16aabaa_odBoxOk 3
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_127 :
    m8b_16aabaa_odBoxOk 3
      ⟨967, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_128 :
    m8b_16aabaa_odBoxOk 3
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_129 :
    m8b_16aabaa_odBoxOk 3
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_130 :
    m8b_16aabaa_odBoxOk 3
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_131 :
    m8b_16aabaa_odBoxOk 3
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_132 :
    m8b_16aabaa_odBoxOk 3
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_133 :
    m8b_16aabaa_odBoxOk 3
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_134 :
    m8b_16aabaa_odBoxOk 3
      ⟨1191, 1255, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_135 :
    m8b_16aabaa_odBoxOk 3
      ⟨1255, 1319, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_136 :
    m8b_16aabaa_odBoxOk 3
      ⟨1319, 1383, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_137 :
    m8b_16aabaa_odBoxOk 3
      ⟨1383, 1447, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_138 :
    m8b_16aabaa_odBoxOk 3
      ⟨1447, 1511, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_139 :
    m8b_16aabaa_odBoxOk 3
      ⟨1511, 1575, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_140 :
    m8b_16aabaa_odBoxOk 3
      ⟨1575, 1639, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_141 :
    m8b_16aabaa_odBoxOk 3
      ⟨1639, 1703, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_142 :
    m8b_16aabaa_odBoxOk 3
      ⟨1703, 1767, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_143 :
    m8b_16aabaa_odBoxOk 3
      ⟨1767, 1831, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_144 :
    m8b_16aabaa_odBoxOk 3
      ⟨1831, 1959, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_145 :
    m8b_16aabaa_odBoxOk 3
      ⟨1959, 2087, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_146 :
    m8b_16aabaa_odBoxOk 3
      ⟨2087, 2215, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_147 :
    m8b_16aabaa_odBoxOk 3
      ⟨2215, 2343, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_148 :
    m8b_16aabaa_odBoxOk 3
      ⟨2343, 2471, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_149 :
    m8b_16aabaa_odBoxOk 3
      ⟨2471, 2599, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_150 :
    m8b_16aabaa_odBoxOk 3
      ⟨2599, 2727, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_151 :
    m8b_16aabaa_odBoxOk 3
      ⟨2727, 2855, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_152 :
    m8b_16aabaa_odBoxOk 3
      ⟨2855, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      323 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      4 1 (m8b_16aabaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_59 <|
  hr
private theorem m8b_16aabaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      791 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      323 64 (m8b_16aabaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_119 <|
  hr
private theorem m8b_16aabaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      791 64 m8b_16aabaa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od3_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aabaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 3
      48 1
      4 1 m8b_16aabaa_od3_boxes = true :=
  m8b_16aabaa_od3_ok_s0 <|
  m8b_16aabaa_od3_ok_s1 <|
  m8b_16aabaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
