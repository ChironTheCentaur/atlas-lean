/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.26,1.2615]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00aa_od3_0 :
    b3b_00aa_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_1 :
    b3b_00aa_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_2 :
    b3b_00aa_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_3 :
    b3b_00aa_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_4 :
    b3b_00aa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_5 :
    b3b_00aa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_6 :
    b3b_00aa_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_7 :
    b3b_00aa_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_8 :
    b3b_00aa_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_9 :
    b3b_00aa_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_10 :
    b3b_00aa_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_11 :
    b3b_00aa_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_12 :
    b3b_00aa_odBoxOk 3
      ⟨143, 144, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_13 :
    b3b_00aa_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_14 :
    b3b_00aa_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_15 :
    b3b_00aa_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_16 :
    b3b_00aa_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_17 :
    b3b_00aa_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_18 :
    b3b_00aa_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_19 :
    b3b_00aa_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_20 :
    b3b_00aa_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_21 :
    b3b_00aa_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_22 :
    b3b_00aa_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_23 :
    b3b_00aa_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_24 :
    b3b_00aa_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_25 :
    b3b_00aa_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_26 :
    b3b_00aa_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_27 :
    b3b_00aa_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_28 :
    b3b_00aa_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_29 :
    b3b_00aa_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_30 :
    b3b_00aa_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_31 :
    b3b_00aa_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_32 :
    b3b_00aa_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_33 :
    b3b_00aa_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_34 :
    b3b_00aa_odBoxOk 3
      ⟨309, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_35 :
    b3b_00aa_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_36 :
    b3b_00aa_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_37 :
    b3b_00aa_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_38 :
    b3b_00aa_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_39 :
    b3b_00aa_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_40 :
    b3b_00aa_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_41 :
    b3b_00aa_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_42 :
    b3b_00aa_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_43 :
    b3b_00aa_odBoxOk 3
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_44 :
    b3b_00aa_odBoxOk 3
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_45 :
    b3b_00aa_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_46 :
    b3b_00aa_odBoxOk 3
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_47 :
    b3b_00aa_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_48 :
    b3b_00aa_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_49 :
    b3b_00aa_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_50 :
    b3b_00aa_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_51 :
    b3b_00aa_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_52 :
    b3b_00aa_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_53 :
    b3b_00aa_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_54 :
    b3b_00aa_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_55 :
    b3b_00aa_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_56 :
    b3b_00aa_odBoxOk 3
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_57 :
    b3b_00aa_odBoxOk 3
      ⟨355, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_58 :
    b3b_00aa_odBoxOk 3
      ⟨359, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_59 :
    b3b_00aa_odBoxOk 3
      ⟨363, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_60 :
    b3b_00aa_odBoxOk 3
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_61 :
    b3b_00aa_odBoxOk 3
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_62 :
    b3b_00aa_odBoxOk 3
      ⟨375, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_63 :
    b3b_00aa_odBoxOk 3
      ⟨379, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_64 :
    b3b_00aa_odBoxOk 3
      ⟨383, 387, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_65 :
    b3b_00aa_odBoxOk 3
      ⟨387, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_66 :
    b3b_00aa_odBoxOk 3
      ⟨391, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_67 :
    b3b_00aa_odBoxOk 3
      ⟨395, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_68 :
    b3b_00aa_odBoxOk 3
      ⟨399, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_69 :
    b3b_00aa_odBoxOk 3
      ⟨403, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_70 :
    b3b_00aa_odBoxOk 3
      ⟨407, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_71 :
    b3b_00aa_odBoxOk 3
      ⟨411, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_72 :
    b3b_00aa_odBoxOk 3
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_73 :
    b3b_00aa_odBoxOk 3
      ⟨419, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_74 :
    b3b_00aa_odBoxOk 3
      ⟨423, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_75 :
    b3b_00aa_odBoxOk 3
      ⟨427, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_76 :
    b3b_00aa_odBoxOk 3
      ⟨431, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_77 :
    b3b_00aa_odBoxOk 3
      ⟨435, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_78 :
    b3b_00aa_odBoxOk 3
      ⟨439, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_79 :
    b3b_00aa_odBoxOk 3
      ⟨443, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_80 :
    b3b_00aa_odBoxOk 3
      ⟨447, 451, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_81 :
    b3b_00aa_odBoxOk 3
      ⟨451, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_82 :
    b3b_00aa_odBoxOk 3
      ⟨455, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_83 :
    b3b_00aa_odBoxOk 3
      ⟨459, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_84 :
    b3b_00aa_odBoxOk 3
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_85 :
    b3b_00aa_odBoxOk 3
      ⟨467, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_86 :
    b3b_00aa_odBoxOk 3
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_87 :
    b3b_00aa_odBoxOk 3
      ⟨475, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_88 :
    b3b_00aa_odBoxOk 3
      ⟨479, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_89 :
    b3b_00aa_odBoxOk 3
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_90 :
    b3b_00aa_odBoxOk 3
      ⟨487, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_91 :
    b3b_00aa_odBoxOk 3
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_92 :
    b3b_00aa_odBoxOk 3
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_93 :
    b3b_00aa_odBoxOk 3
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_94 :
    b3b_00aa_odBoxOk 3
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_95 :
    b3b_00aa_odBoxOk 3
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_96 :
    b3b_00aa_odBoxOk 3
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_97 :
    b3b_00aa_odBoxOk 3
      ⟨515, 519, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_98 :
    b3b_00aa_odBoxOk 3
      ⟨519, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_99 :
    b3b_00aa_odBoxOk 3
      ⟨523, 531, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_100 :
    b3b_00aa_odBoxOk 3
      ⟨531, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_101 :
    b3b_00aa_odBoxOk 3
      ⟨539, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_102 :
    b3b_00aa_odBoxOk 3
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_103 :
    b3b_00aa_odBoxOk 3
      ⟨555, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_104 :
    b3b_00aa_odBoxOk 3
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_105 :
    b3b_00aa_odBoxOk 3
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_106 :
    b3b_00aa_odBoxOk 3
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_107 :
    b3b_00aa_odBoxOk 3
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_108 :
    b3b_00aa_odBoxOk 3
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_109 :
    b3b_00aa_odBoxOk 3
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_110 :
    b3b_00aa_odBoxOk 3
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_111 :
    b3b_00aa_odBoxOk 3
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_112 :
    b3b_00aa_odBoxOk 3
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_113 :
    b3b_00aa_odBoxOk 3
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_114 :
    b3b_00aa_odBoxOk 3
      ⟨643, 651, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_115 :
    b3b_00aa_odBoxOk 3
      ⟨651, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_116 :
    b3b_00aa_odBoxOk 3
      ⟨659, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_117 :
    b3b_00aa_odBoxOk 3
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_118 :
    b3b_00aa_odBoxOk 3
      ⟨691, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_119 :
    b3b_00aa_odBoxOk 3
      ⟨707, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_120 :
    b3b_00aa_odBoxOk 3
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_121 :
    b3b_00aa_odBoxOk 3
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_122 :
    b3b_00aa_odBoxOk 3
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_123 :
    b3b_00aa_odBoxOk 3
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_124 :
    b3b_00aa_odBoxOk 3
      ⟨787, 803, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_125 :
    b3b_00aa_odBoxOk 3
      ⟨803, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_126 :
    b3b_00aa_odBoxOk 3
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_127 :
    b3b_00aa_odBoxOk 3
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_128 :
    b3b_00aa_odBoxOk 3
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_129 :
    b3b_00aa_odBoxOk 3
      ⟨867, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_130 :
    b3b_00aa_odBoxOk 3
      ⟨883, 915, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_131 :
    b3b_00aa_odBoxOk 3
      ⟨915, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_132 :
    b3b_00aa_odBoxOk 3
      ⟨947, 979, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_133 :
    b3b_00aa_odBoxOk 3
      ⟨979, 1011, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_134 :
    b3b_00aa_odBoxOk 3
      ⟨1011, 1043, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_135 :
    b3b_00aa_odBoxOk 3
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_136 :
    b3b_00aa_odBoxOk 3
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_137 :
    b3b_00aa_odBoxOk 3
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_138 :
    b3b_00aa_odBoxOk 3
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_139 :
    b3b_00aa_odBoxOk 3
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_140 :
    b3b_00aa_odBoxOk 3
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_141 :
    b3b_00aa_odBoxOk 3
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_142 :
    b3b_00aa_odBoxOk 3
      ⟨1267, 1299, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_143 :
    b3b_00aa_odBoxOk 3
      ⟨1299, 1331, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_144 :
    b3b_00aa_odBoxOk 3
      ⟨1331, 1395, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_145 :
    b3b_00aa_odBoxOk 3
      ⟨1395, 1459, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_146 :
    b3b_00aa_odBoxOk 3
      ⟨1459, 1523, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_147 :
    b3b_00aa_odBoxOk 3
      ⟨1523, 1587, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_148 :
    b3b_00aa_odBoxOk 3
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_149 :
    b3b_00aa_odBoxOk 3
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_150 :
    b3b_00aa_odBoxOk 3
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_151 :
    b3b_00aa_odBoxOk 3
      ⟨1779, 1843, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_152 :
    b3b_00aa_odBoxOk 3
      ⟨1843, 1907, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_153 :
    b3b_00aa_odBoxOk 3
      ⟨1907, 1971, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_154 :
    b3b_00aa_odBoxOk 3
      ⟨1971, 2035, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_155 :
    b3b_00aa_odBoxOk 3
      ⟨2035, 2099, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_156 :
    b3b_00aa_odBoxOk 3
      ⟨2099, 2163, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_157 :
    b3b_00aa_odBoxOk 3
      ⟨2163, 2291, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_158 :
    b3b_00aa_odBoxOk 3
      ⟨2291, 2419, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_159 :
    b3b_00aa_odBoxOk 3
      ⟨2419, 2547, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_160 :
    b3b_00aa_odBoxOk 3
      ⟨2547, 2675, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_161 :
    b3b_00aa_odBoxOk 3
      ⟨2675, 2803, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_162 :
    b3b_00aa_odBoxOk 3
      ⟨2803, 2931, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_163 :
    b3b_00aa_odBoxOk 3
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00aa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      367 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      4 1 (b3b_00aa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_59 <|
  hr
private theorem b3b_00aa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      723 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      367 64 (b3b_00aa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_119 <|
  hr
private theorem b3b_00aa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      723 64 b3b_00aa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_od3_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_00aa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_pPos b3b_00aa_pNeg b3b_00aa_pPosCol b3b_00aa_pNegCol
      5170 5184 12600 12615 10000 3
      48 1
      4 1 b3b_00aa_od3_boxes = true :=
  b3b_00aa_od3_ok_s0 <|
  b3b_00aa_od3_ok_s1 <|
  b3b_00aa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
