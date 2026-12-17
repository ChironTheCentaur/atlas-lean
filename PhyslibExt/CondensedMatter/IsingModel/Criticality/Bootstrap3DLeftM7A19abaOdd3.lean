/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A19abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.205,1.20625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_19aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_19aba_od3_0 :
    m7a_19aba_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_1 :
    m7a_19aba_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_2 :
    m7a_19aba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_3 :
    m7a_19aba_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_4 :
    m7a_19aba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_5 :
    m7a_19aba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_6 :
    m7a_19aba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_7 :
    m7a_19aba_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_8 :
    m7a_19aba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_9 :
    m7a_19aba_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_10 :
    m7a_19aba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_11 :
    m7a_19aba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_12 :
    m7a_19aba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_13 :
    m7a_19aba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_14 :
    m7a_19aba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_15 :
    m7a_19aba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_16 :
    m7a_19aba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_17 :
    m7a_19aba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_18 :
    m7a_19aba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_19 :
    m7a_19aba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_20 :
    m7a_19aba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_21 :
    m7a_19aba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_22 :
    m7a_19aba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_23 :
    m7a_19aba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_24 :
    m7a_19aba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_25 :
    m7a_19aba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_26 :
    m7a_19aba_odBoxOk 3
      ⟨294, 295, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_27 :
    m7a_19aba_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_28 :
    m7a_19aba_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_29 :
    m7a_19aba_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_30 :
    m7a_19aba_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_31 :
    m7a_19aba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_32 :
    m7a_19aba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_33 :
    m7a_19aba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_34 :
    m7a_19aba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_35 :
    m7a_19aba_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_36 :
    m7a_19aba_odBoxOk 3
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_37 :
    m7a_19aba_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_38 :
    m7a_19aba_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_39 :
    m7a_19aba_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_40 :
    m7a_19aba_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_41 :
    m7a_19aba_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_42 :
    m7a_19aba_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_43 :
    m7a_19aba_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_44 :
    m7a_19aba_odBoxOk 3
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_45 :
    m7a_19aba_odBoxOk 3
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_46 :
    m7a_19aba_odBoxOk 3
      ⟨325, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_47 :
    m7a_19aba_odBoxOk 3
      ⟨327, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_48 :
    m7a_19aba_odBoxOk 3
      ⟨331, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_49 :
    m7a_19aba_odBoxOk 3
      ⟨335, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_50 :
    m7a_19aba_odBoxOk 3
      ⟨339, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_51 :
    m7a_19aba_odBoxOk 3
      ⟨343, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_52 :
    m7a_19aba_odBoxOk 3
      ⟨347, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_53 :
    m7a_19aba_odBoxOk 3
      ⟨351, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_54 :
    m7a_19aba_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_55 :
    m7a_19aba_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_56 :
    m7a_19aba_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_57 :
    m7a_19aba_odBoxOk 3
      ⟨367, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_58 :
    m7a_19aba_odBoxOk 3
      ⟨371, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_59 :
    m7a_19aba_odBoxOk 3
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_60 :
    m7a_19aba_odBoxOk 3
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_61 :
    m7a_19aba_odBoxOk 3
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_62 :
    m7a_19aba_odBoxOk 3
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_63 :
    m7a_19aba_odBoxOk 3
      ⟨391, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_64 :
    m7a_19aba_odBoxOk 3
      ⟨395, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_65 :
    m7a_19aba_odBoxOk 3
      ⟨399, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_66 :
    m7a_19aba_odBoxOk 3
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_67 :
    m7a_19aba_odBoxOk 3
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_68 :
    m7a_19aba_odBoxOk 3
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_69 :
    m7a_19aba_odBoxOk 3
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_70 :
    m7a_19aba_odBoxOk 3
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_71 :
    m7a_19aba_odBoxOk 3
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_72 :
    m7a_19aba_odBoxOk 3
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_73 :
    m7a_19aba_odBoxOk 3
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_74 :
    m7a_19aba_odBoxOk 3
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_75 :
    m7a_19aba_odBoxOk 3
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_76 :
    m7a_19aba_odBoxOk 3
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_77 :
    m7a_19aba_odBoxOk 3
      ⟨447, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_78 :
    m7a_19aba_odBoxOk 3
      ⟨451, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_79 :
    m7a_19aba_odBoxOk 3
      ⟨455, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_80 :
    m7a_19aba_odBoxOk 3
      ⟨459, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_81 :
    m7a_19aba_odBoxOk 3
      ⟨463, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_82 :
    m7a_19aba_odBoxOk 3
      ⟨467, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_83 :
    m7a_19aba_odBoxOk 3
      ⟨471, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_84 :
    m7a_19aba_odBoxOk 3
      ⟨475, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_85 :
    m7a_19aba_odBoxOk 3
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_86 :
    m7a_19aba_odBoxOk 3
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_87 :
    m7a_19aba_odBoxOk 3
      ⟨487, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_88 :
    m7a_19aba_odBoxOk 3
      ⟨491, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_89 :
    m7a_19aba_odBoxOk 3
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_90 :
    m7a_19aba_odBoxOk 3
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_91 :
    m7a_19aba_odBoxOk 3
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_92 :
    m7a_19aba_odBoxOk 3
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_93 :
    m7a_19aba_odBoxOk 3
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_94 :
    m7a_19aba_odBoxOk 3
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_95 :
    m7a_19aba_odBoxOk 3
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_96 :
    m7a_19aba_odBoxOk 3
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_97 :
    m7a_19aba_odBoxOk 3
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_98 :
    m7a_19aba_odBoxOk 3
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_99 :
    m7a_19aba_odBoxOk 3
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_100 :
    m7a_19aba_odBoxOk 3
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_101 :
    m7a_19aba_odBoxOk 3
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_102 :
    m7a_19aba_odBoxOk 3
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_103 :
    m7a_19aba_odBoxOk 3
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_104 :
    m7a_19aba_odBoxOk 3
      ⟨555, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_105 :
    m7a_19aba_odBoxOk 3
      ⟨563, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_106 :
    m7a_19aba_odBoxOk 3
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_107 :
    m7a_19aba_odBoxOk 3
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_108 :
    m7a_19aba_odBoxOk 3
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_109 :
    m7a_19aba_odBoxOk 3
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_110 :
    m7a_19aba_odBoxOk 3
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_111 :
    m7a_19aba_odBoxOk 3
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_112 :
    m7a_19aba_odBoxOk 3
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_113 :
    m7a_19aba_odBoxOk 3
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_114 :
    m7a_19aba_odBoxOk 3
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_115 :
    m7a_19aba_odBoxOk 3
      ⟨643, 651, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_116 :
    m7a_19aba_odBoxOk 3
      ⟨651, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_117 :
    m7a_19aba_odBoxOk 3
      ⟨659, 667, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_118 :
    m7a_19aba_odBoxOk 3
      ⟨667, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_119 :
    m7a_19aba_odBoxOk 3
      ⟨683, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_120 :
    m7a_19aba_odBoxOk 3
      ⟨699, 715, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_121 :
    m7a_19aba_odBoxOk 3
      ⟨715, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_122 :
    m7a_19aba_odBoxOk 3
      ⟨731, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_123 :
    m7a_19aba_odBoxOk 3
      ⟨747, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_124 :
    m7a_19aba_odBoxOk 3
      ⟨763, 779, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_125 :
    m7a_19aba_odBoxOk 3
      ⟨779, 795, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_126 :
    m7a_19aba_odBoxOk 3
      ⟨795, 811, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_127 :
    m7a_19aba_odBoxOk 3
      ⟨811, 827, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_128 :
    m7a_19aba_odBoxOk 3
      ⟨827, 843, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_129 :
    m7a_19aba_odBoxOk 3
      ⟨843, 859, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_130 :
    m7a_19aba_odBoxOk 3
      ⟨859, 875, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_131 :
    m7a_19aba_odBoxOk 3
      ⟨875, 907, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_132 :
    m7a_19aba_odBoxOk 3
      ⟨907, 939, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_133 :
    m7a_19aba_odBoxOk 3
      ⟨939, 971, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_134 :
    m7a_19aba_odBoxOk 3
      ⟨971, 1003, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_135 :
    m7a_19aba_odBoxOk 3
      ⟨1003, 1035, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_136 :
    m7a_19aba_odBoxOk 3
      ⟨1035, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_137 :
    m7a_19aba_odBoxOk 3
      ⟨1067, 1099, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_138 :
    m7a_19aba_odBoxOk 3
      ⟨1099, 1131, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_139 :
    m7a_19aba_odBoxOk 3
      ⟨1131, 1163, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_140 :
    m7a_19aba_odBoxOk 3
      ⟨1163, 1195, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_141 :
    m7a_19aba_odBoxOk 3
      ⟨1195, 1227, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_142 :
    m7a_19aba_odBoxOk 3
      ⟨1227, 1259, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_143 :
    m7a_19aba_odBoxOk 3
      ⟨1259, 1323, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_144 :
    m7a_19aba_odBoxOk 3
      ⟨1323, 1387, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_145 :
    m7a_19aba_odBoxOk 3
      ⟨1387, 1451, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_146 :
    m7a_19aba_odBoxOk 3
      ⟨1451, 1515, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_147 :
    m7a_19aba_odBoxOk 3
      ⟨1515, 1579, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_148 :
    m7a_19aba_odBoxOk 3
      ⟨1579, 1643, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_149 :
    m7a_19aba_odBoxOk 3
      ⟨1643, 1707, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_150 :
    m7a_19aba_odBoxOk 3
      ⟨1707, 1771, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_151 :
    m7a_19aba_odBoxOk 3
      ⟨1771, 1835, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_152 :
    m7a_19aba_odBoxOk 3
      ⟨1835, 1899, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_153 :
    m7a_19aba_odBoxOk 3
      ⟨1899, 1963, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_154 :
    m7a_19aba_odBoxOk 3
      ⟨1963, 2027, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_155 :
    m7a_19aba_odBoxOk 3
      ⟨2027, 2155, 64, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_156 :
    m7a_19aba_odBoxOk 3
      ⟨2155, 2283, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_157 :
    m7a_19aba_odBoxOk 3
      ⟨2283, 2411, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_158 :
    m7a_19aba_odBoxOk 3
      ⟨2411, 2539, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_159 :
    m7a_19aba_odBoxOk 3
      ⟨2539, 2667, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_160 :
    m7a_19aba_odBoxOk 3
      ⟨2667, 2795, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_161 :
    m7a_19aba_odBoxOk 3
      ⟨2795, 2923, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_162 :
    m7a_19aba_odBoxOk 3
      ⟨2923, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      379 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      4 1 (m7a_19aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_59 <|
  hr
private theorem m7a_19aba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      699 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      379 64 (m7a_19aba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_119 <|
  hr
private theorem m7a_19aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      699 64 m7a_19aba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19aba_od3_162 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_19aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19aba_pPos m7a_19aba_pNeg m7a_19aba_pPosCol m7a_19aba_pNegCol
      2057 2060 4820 4825 4000 3
      48 1
      4 1 m7a_19aba_od3_boxes = true :=
  m7a_19aba_od3_ok_s0 <|
  m7a_19aba_od3_ok_s1 <|
  m7a_19aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
