/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od2_0 :
    b3b_09bbaba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_1 :
    b3b_09bbaba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_2 :
    b3b_09bbaba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_3 :
    b3b_09bbaba_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_4 :
    b3b_09bbaba_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_5 :
    b3b_09bbaba_odBoxOk 2
      ⟨105, 106, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_6 :
    b3b_09bbaba_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_7 :
    b3b_09bbaba_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_8 :
    b3b_09bbaba_odBoxOk 2
      ⟨108, 109, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_9 :
    b3b_09bbaba_odBoxOk 2
      ⟨109, 110, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_10 :
    b3b_09bbaba_odBoxOk 2
      ⟨220, 221, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_11 :
    b3b_09bbaba_odBoxOk 2
      ⟨221, 222, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_12 :
    b3b_09bbaba_odBoxOk 2
      ⟨222, 223, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_13 :
    b3b_09bbaba_odBoxOk 2
      ⟨223, 224, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_14 :
    b3b_09bbaba_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_15 :
    b3b_09bbaba_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_16 :
    b3b_09bbaba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_17 :
    b3b_09bbaba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_18 :
    b3b_09bbaba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_19 :
    b3b_09bbaba_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_20 :
    b3b_09bbaba_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_21 :
    b3b_09bbaba_odBoxOk 2
      ⟨231, 232, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_22 :
    b3b_09bbaba_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_23 :
    b3b_09bbaba_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_24 :
    b3b_09bbaba_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_25 :
    b3b_09bbaba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_26 :
    b3b_09bbaba_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_27 :
    b3b_09bbaba_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_28 :
    b3b_09bbaba_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_29 :
    b3b_09bbaba_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_30 :
    b3b_09bbaba_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_31 :
    b3b_09bbaba_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_32 :
    b3b_09bbaba_odBoxOk 2
      ⟨126, 127, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_33 :
    b3b_09bbaba_odBoxOk 2
      ⟨127, 128, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_34 :
    b3b_09bbaba_odBoxOk 2
      ⟨128, 129, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_35 :
    b3b_09bbaba_odBoxOk 2
      ⟨129, 130, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_36 :
    b3b_09bbaba_odBoxOk 2
      ⟨130, 131, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_37 :
    b3b_09bbaba_odBoxOk 2
      ⟨131, 132, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_38 :
    b3b_09bbaba_odBoxOk 2
      ⟨132, 133, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_39 :
    b3b_09bbaba_odBoxOk 2
      ⟨133, 134, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_40 :
    b3b_09bbaba_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_41 :
    b3b_09bbaba_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_42 :
    b3b_09bbaba_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_43 :
    b3b_09bbaba_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_44 :
    b3b_09bbaba_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_45 :
    b3b_09bbaba_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_46 :
    b3b_09bbaba_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_47 :
    b3b_09bbaba_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_48 :
    b3b_09bbaba_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_49 :
    b3b_09bbaba_odBoxOk 2
      ⟨143, 144, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_50 :
    b3b_09bbaba_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_51 :
    b3b_09bbaba_odBoxOk 2
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_52 :
    b3b_09bbaba_odBoxOk 2
      ⟨292, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_53 :
    b3b_09bbaba_odBoxOk 2
      ⟨293, 294, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_54 :
    b3b_09bbaba_odBoxOk 2
      ⟨294, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_55 :
    b3b_09bbaba_odBoxOk 2
      ⟨295, 296, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_56 :
    b3b_09bbaba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_57 :
    b3b_09bbaba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_58 :
    b3b_09bbaba_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_59 :
    b3b_09bbaba_odBoxOk 2
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_60 :
    b3b_09bbaba_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_61 :
    b3b_09bbaba_odBoxOk 2
      ⟨301, 302, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_62 :
    b3b_09bbaba_odBoxOk 2
      ⟨302, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_63 :
    b3b_09bbaba_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_64 :
    b3b_09bbaba_odBoxOk 2
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_65 :
    b3b_09bbaba_odBoxOk 2
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_66 :
    b3b_09bbaba_odBoxOk 2
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_67 :
    b3b_09bbaba_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_68 :
    b3b_09bbaba_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_69 :
    b3b_09bbaba_odBoxOk 2
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_70 :
    b3b_09bbaba_odBoxOk 2
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_71 :
    b3b_09bbaba_odBoxOk 2
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_72 :
    b3b_09bbaba_odBoxOk 2
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_73 :
    b3b_09bbaba_odBoxOk 2
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_74 :
    b3b_09bbaba_odBoxOk 2
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_75 :
    b3b_09bbaba_odBoxOk 2
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_76 :
    b3b_09bbaba_odBoxOk 2
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_77 :
    b3b_09bbaba_odBoxOk 2
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_78 :
    b3b_09bbaba_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_79 :
    b3b_09bbaba_odBoxOk 2
      ⟨351, 355, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_80 :
    b3b_09bbaba_odBoxOk 2
      ⟨355, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_81 :
    b3b_09bbaba_odBoxOk 2
      ⟨363, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_82 :
    b3b_09bbaba_odBoxOk 2
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_83 :
    b3b_09bbaba_odBoxOk 2
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_84 :
    b3b_09bbaba_odBoxOk 2
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_85 :
    b3b_09bbaba_odBoxOk 2
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_86 :
    b3b_09bbaba_odBoxOk 2
      ⟨403, 411, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_87 :
    b3b_09bbaba_odBoxOk 2
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_88 :
    b3b_09bbaba_odBoxOk 2
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_89 :
    b3b_09bbaba_odBoxOk 2
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_90 :
    b3b_09bbaba_odBoxOk 2
      ⟨435, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_91 :
    b3b_09bbaba_odBoxOk 2
      ⟨443, 459, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_92 :
    b3b_09bbaba_odBoxOk 2
      ⟨459, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_93 :
    b3b_09bbaba_odBoxOk 2
      ⟨475, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_94 :
    b3b_09bbaba_odBoxOk 2
      ⟨491, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_95 :
    b3b_09bbaba_odBoxOk 2
      ⟨507, 523, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_96 :
    b3b_09bbaba_odBoxOk 2
      ⟨523, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_97 :
    b3b_09bbaba_odBoxOk 2
      ⟨539, 555, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_98 :
    b3b_09bbaba_odBoxOk 2
      ⟨555, 571, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_99 :
    b3b_09bbaba_odBoxOk 2
      ⟨571, 587, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_100 :
    b3b_09bbaba_odBoxOk 2
      ⟨587, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_101 :
    b3b_09bbaba_odBoxOk 2
      ⟨603, 619, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_102 :
    b3b_09bbaba_odBoxOk 2
      ⟨619, 635, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_103 :
    b3b_09bbaba_odBoxOk 2
      ⟨635, 651, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_104 :
    b3b_09bbaba_odBoxOk 2
      ⟨651, 667, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_105 :
    b3b_09bbaba_odBoxOk 2
      ⟨667, 683, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_106 :
    b3b_09bbaba_odBoxOk 2
      ⟨683, 715, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_107 :
    b3b_09bbaba_odBoxOk 2
      ⟨715, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_108 :
    b3b_09bbaba_odBoxOk 2
      ⟨747, 779, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_109 :
    b3b_09bbaba_odBoxOk 2
      ⟨779, 811, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_110 :
    b3b_09bbaba_odBoxOk 2
      ⟨811, 843, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_111 :
    b3b_09bbaba_odBoxOk 2
      ⟨843, 875, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_112 :
    b3b_09bbaba_odBoxOk 2
      ⟨875, 907, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_113 :
    b3b_09bbaba_odBoxOk 2
      ⟨907, 939, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_114 :
    b3b_09bbaba_odBoxOk 2
      ⟨939, 971, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_115 :
    b3b_09bbaba_odBoxOk 2
      ⟨971, 1003, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_116 :
    b3b_09bbaba_odBoxOk 2
      ⟨1003, 1035, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_117 :
    b3b_09bbaba_odBoxOk 2
      ⟨1035, 1099, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_118 :
    b3b_09bbaba_odBoxOk 2
      ⟨1099, 1163, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_119 :
    b3b_09bbaba_odBoxOk 2
      ⟨1163, 1227, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_120 :
    b3b_09bbaba_odBoxOk 2
      ⟨1227, 1291, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_121 :
    b3b_09bbaba_odBoxOk 2
      ⟨1291, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_122 :
    b3b_09bbaba_odBoxOk 2
      ⟨1355, 1419, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_123 :
    b3b_09bbaba_odBoxOk 2
      ⟨1419, 1483, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_124 :
    b3b_09bbaba_odBoxOk 2
      ⟨1483, 1547, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_125 :
    b3b_09bbaba_odBoxOk 2
      ⟨1547, 1611, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_126 :
    b3b_09bbaba_odBoxOk 2
      ⟨1611, 1739, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_127 :
    b3b_09bbaba_odBoxOk 2
      ⟨1739, 1867, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_128 :
    b3b_09bbaba_odBoxOk 2
      ⟨1867, 1995, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_129 :
    b3b_09bbaba_odBoxOk 2
      ⟨1995, 2123, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_130 :
    b3b_09bbaba_odBoxOk 2
      ⟨2123, 2251, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_131 :
    b3b_09bbaba_odBoxOk 2
      ⟨2251, 2379, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_132 :
    b3b_09bbaba_odBoxOk 2
      ⟨2379, 2507, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_133 :
    b3b_09bbaba_odBoxOk 2
      ⟨2507, 2635, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_134 :
    b3b_09bbaba_odBoxOk 2
      ⟨2635, 2891, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_135 :
    b3b_09bbaba_odBoxOk 2
      ⟨2891, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      300 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      3 1 (b3b_09bbaba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_59 <|
  hr
private theorem b3b_09bbaba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      1227 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      300 64 (b3b_09bbaba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_119 <|
  hr
private theorem b3b_09bbaba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      1227 64 b3b_09bbaba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od2_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbaba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2
      48 1
      3 1 b3b_09bbaba_od2_boxes = true :=
  b3b_09bbaba_od2_ok_s0 <|
  b3b_09bbaba_od2_ok_s1 <|
  b3b_09bbaba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
