/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR06baCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.377188,1.377891]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hbbr_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_06ba_od3_0 :
    m7hbbr_06ba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_1 :
    m7hbbr_06ba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_2 :
    m7hbbr_06ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_3 :
    m7hbbr_06ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_4 :
    m7hbbr_06ba_odBoxOk 3
      ⟨132, 133, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_5 :
    m7hbbr_06ba_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_6 :
    m7hbbr_06ba_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_7 :
    m7hbbr_06ba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_8 :
    m7hbbr_06ba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_9 :
    m7hbbr_06ba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_10 :
    m7hbbr_06ba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_11 :
    m7hbbr_06ba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_12 :
    m7hbbr_06ba_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_13 :
    m7hbbr_06ba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_14 :
    m7hbbr_06ba_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_15 :
    m7hbbr_06ba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_16 :
    m7hbbr_06ba_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_17 :
    m7hbbr_06ba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_18 :
    m7hbbr_06ba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_19 :
    m7hbbr_06ba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_20 :
    m7hbbr_06ba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_21 :
    m7hbbr_06ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_22 :
    m7hbbr_06ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_23 :
    m7hbbr_06ba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_24 :
    m7hbbr_06ba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_25 :
    m7hbbr_06ba_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_26 :
    m7hbbr_06ba_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_27 :
    m7hbbr_06ba_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_28 :
    m7hbbr_06ba_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_29 :
    m7hbbr_06ba_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_30 :
    m7hbbr_06ba_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_31 :
    m7hbbr_06ba_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_32 :
    m7hbbr_06ba_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_33 :
    m7hbbr_06ba_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_34 :
    m7hbbr_06ba_odBoxOk 3
      ⟨298, 299, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_35 :
    m7hbbr_06ba_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_36 :
    m7hbbr_06ba_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_37 :
    m7hbbr_06ba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_38 :
    m7hbbr_06ba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_39 :
    m7hbbr_06ba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_40 :
    m7hbbr_06ba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_41 :
    m7hbbr_06ba_odBoxOk 3
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_42 :
    m7hbbr_06ba_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_43 :
    m7hbbr_06ba_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_44 :
    m7hbbr_06ba_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_45 :
    m7hbbr_06ba_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_46 :
    m7hbbr_06ba_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_47 :
    m7hbbr_06ba_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_48 :
    m7hbbr_06ba_odBoxOk 3
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_49 :
    m7hbbr_06ba_odBoxOk 3
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_50 :
    m7hbbr_06ba_odBoxOk 3
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_51 :
    m7hbbr_06ba_odBoxOk 3
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_52 :
    m7hbbr_06ba_odBoxOk 3
      ⟨335, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_53 :
    m7hbbr_06ba_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_54 :
    m7hbbr_06ba_odBoxOk 3
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_55 :
    m7hbbr_06ba_odBoxOk 3
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_56 :
    m7hbbr_06ba_odBoxOk 3
      ⟨351, 355, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_57 :
    m7hbbr_06ba_odBoxOk 3
      ⟨355, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_58 :
    m7hbbr_06ba_odBoxOk 3
      ⟨363, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_59 :
    m7hbbr_06ba_odBoxOk 3
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_60 :
    m7hbbr_06ba_odBoxOk 3
      ⟨379, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_61 :
    m7hbbr_06ba_odBoxOk 3
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_62 :
    m7hbbr_06ba_odBoxOk 3
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_63 :
    m7hbbr_06ba_odBoxOk 3
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_64 :
    m7hbbr_06ba_odBoxOk 3
      ⟨411, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_65 :
    m7hbbr_06ba_odBoxOk 3
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_66 :
    m7hbbr_06ba_odBoxOk 3
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_67 :
    m7hbbr_06ba_odBoxOk 3
      ⟨435, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_68 :
    m7hbbr_06ba_odBoxOk 3
      ⟨443, 451, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_69 :
    m7hbbr_06ba_odBoxOk 3
      ⟨451, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_70 :
    m7hbbr_06ba_odBoxOk 3
      ⟨459, 467, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_71 :
    m7hbbr_06ba_odBoxOk 3
      ⟨467, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_72 :
    m7hbbr_06ba_odBoxOk 3
      ⟨483, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_73 :
    m7hbbr_06ba_odBoxOk 3
      ⟨499, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_74 :
    m7hbbr_06ba_odBoxOk 3
      ⟨515, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_75 :
    m7hbbr_06ba_odBoxOk 3
      ⟨531, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_76 :
    m7hbbr_06ba_odBoxOk 3
      ⟨547, 563, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_77 :
    m7hbbr_06ba_odBoxOk 3
      ⟨563, 579, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_78 :
    m7hbbr_06ba_odBoxOk 3
      ⟨579, 595, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_79 :
    m7hbbr_06ba_odBoxOk 3
      ⟨595, 611, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_80 :
    m7hbbr_06ba_odBoxOk 3
      ⟨611, 627, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_81 :
    m7hbbr_06ba_odBoxOk 3
      ⟨627, 643, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_82 :
    m7hbbr_06ba_odBoxOk 3
      ⟨643, 659, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_83 :
    m7hbbr_06ba_odBoxOk 3
      ⟨659, 675, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_84 :
    m7hbbr_06ba_odBoxOk 3
      ⟨675, 691, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_85 :
    m7hbbr_06ba_odBoxOk 3
      ⟨691, 707, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_86 :
    m7hbbr_06ba_odBoxOk 3
      ⟨707, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_87 :
    m7hbbr_06ba_odBoxOk 3
      ⟨739, 771, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_88 :
    m7hbbr_06ba_odBoxOk 3
      ⟨771, 803, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_89 :
    m7hbbr_06ba_odBoxOk 3
      ⟨803, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_90 :
    m7hbbr_06ba_odBoxOk 3
      ⟨835, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_91 :
    m7hbbr_06ba_odBoxOk 3
      ⟨867, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_92 :
    m7hbbr_06ba_odBoxOk 3
      ⟨899, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_93 :
    m7hbbr_06ba_odBoxOk 3
      ⟨931, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_94 :
    m7hbbr_06ba_odBoxOk 3
      ⟨963, 995, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_95 :
    m7hbbr_06ba_odBoxOk 3
      ⟨995, 1027, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_96 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1027, 1059, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_97 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1059, 1091, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_98 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1091, 1155, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_99 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1155, 1219, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_100 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1219, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_101 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_102 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_103 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_104 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1475, 1539, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_105 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1539, 1603, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_106 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_107 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_108 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_109 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1795, 1923, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_110 :
    m7hbbr_06ba_odBoxOk 3
      ⟨1923, 2051, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_111 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_112 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_113 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_114 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_115 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_116 :
    m7hbbr_06ba_odBoxOk 3
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_117 :
    m7hbbr_06ba_odBoxOk 3
      ⟨5638, 5891, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_118 :
    m7hbbr_06ba_odBoxOk 3
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 3
      48 1
      379 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 3
      48 1
      4 1 (m7hbbr_06ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_59 <|
  hr
private theorem m7hbbr_06ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 3
      48 1
      379 64 m7hbbr_06ba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od3_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_06ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 3
      48 1
      4 1 m7hbbr_06ba_od3_boxes = true :=
  m7hbbr_06ba_od3_ok_s0 <|
  m7hbbr_06ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
