/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.515,0.51525]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8a_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbaba_od3_0 :
    m8a_15bbaba_odBoxOk 3
      ⟨128, 129, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_1 :
    m8a_15bbaba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_2 :
    m8a_15bbaba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_3 :
    m8a_15bbaba_odBoxOk 3
      ⟨131, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_4 :
    m8a_15bbaba_odBoxOk 3
      ⟨133, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_5 :
    m8a_15bbaba_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_6 :
    m8a_15bbaba_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_7 :
    m8a_15bbaba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_8 :
    m8a_15bbaba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_9 :
    m8a_15bbaba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_10 :
    m8a_15bbaba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_11 :
    m8a_15bbaba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_12 :
    m8a_15bbaba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_13 :
    m8a_15bbaba_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_14 :
    m8a_15bbaba_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_15 :
    m8a_15bbaba_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_16 :
    m8a_15bbaba_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_17 :
    m8a_15bbaba_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_18 :
    m8a_15bbaba_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_19 :
    m8a_15bbaba_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_20 :
    m8a_15bbaba_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_21 :
    m8a_15bbaba_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_22 :
    m8a_15bbaba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_23 :
    m8a_15bbaba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_24 :
    m8a_15bbaba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_25 :
    m8a_15bbaba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_26 :
    m8a_15bbaba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_27 :
    m8a_15bbaba_odBoxOk 3
      ⟨301, 302, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_28 :
    m8a_15bbaba_odBoxOk 3
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_29 :
    m8a_15bbaba_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_30 :
    m8a_15bbaba_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_31 :
    m8a_15bbaba_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_32 :
    m8a_15bbaba_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_33 :
    m8a_15bbaba_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_34 :
    m8a_15bbaba_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_35 :
    m8a_15bbaba_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_36 :
    m8a_15bbaba_odBoxOk 3
      ⟨159, 161, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_37 :
    m8a_15bbaba_odBoxOk 3
      ⟨161, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_38 :
    m8a_15bbaba_odBoxOk 3
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_39 :
    m8a_15bbaba_odBoxOk 3
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_40 :
    m8a_15bbaba_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_41 :
    m8a_15bbaba_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_42 :
    m8a_15bbaba_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_43 :
    m8a_15bbaba_odBoxOk 3
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_44 :
    m8a_15bbaba_odBoxOk 3
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_45 :
    m8a_15bbaba_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_46 :
    m8a_15bbaba_odBoxOk 3
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_47 :
    m8a_15bbaba_odBoxOk 3
      ⟨181, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_48 :
    m8a_15bbaba_odBoxOk 3
      ⟨183, 185, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_49 :
    m8a_15bbaba_odBoxOk 3
      ⟨185, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_50 :
    m8a_15bbaba_odBoxOk 3
      ⟨187, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_51 :
    m8a_15bbaba_odBoxOk 3
      ⟨191, 195, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_52 :
    m8a_15bbaba_odBoxOk 3
      ⟨195, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_53 :
    m8a_15bbaba_odBoxOk 3
      ⟨199, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_54 :
    m8a_15bbaba_odBoxOk 3
      ⟨203, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_55 :
    m8a_15bbaba_odBoxOk 3
      ⟨207, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_56 :
    m8a_15bbaba_odBoxOk 3
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_57 :
    m8a_15bbaba_odBoxOk 3
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_58 :
    m8a_15bbaba_odBoxOk 3
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_59 :
    m8a_15bbaba_odBoxOk 3
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_60 :
    m8a_15bbaba_odBoxOk 3
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_61 :
    m8a_15bbaba_odBoxOk 3
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_62 :
    m8a_15bbaba_odBoxOk 3
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_63 :
    m8a_15bbaba_odBoxOk 3
      ⟨239, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_64 :
    m8a_15bbaba_odBoxOk 3
      ⟨243, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_65 :
    m8a_15bbaba_odBoxOk 3
      ⟨247, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_66 :
    m8a_15bbaba_odBoxOk 3
      ⟨251, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_67 :
    m8a_15bbaba_odBoxOk 3
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_68 :
    m8a_15bbaba_odBoxOk 3
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_69 :
    m8a_15bbaba_odBoxOk 3
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_70 :
    m8a_15bbaba_odBoxOk 3
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_71 :
    m8a_15bbaba_odBoxOk 3
      ⟨263, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_72 :
    m8a_15bbaba_odBoxOk 3
      ⟨265, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_73 :
    m8a_15bbaba_odBoxOk 3
      ⟨267, 271, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_74 :
    m8a_15bbaba_odBoxOk 3
      ⟨271, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_75 :
    m8a_15bbaba_odBoxOk 3
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_76 :
    m8a_15bbaba_odBoxOk 3
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_77 :
    m8a_15bbaba_odBoxOk 3
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_78 :
    m8a_15bbaba_odBoxOk 3
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_79 :
    m8a_15bbaba_odBoxOk 3
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_80 :
    m8a_15bbaba_odBoxOk 3
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_81 :
    m8a_15bbaba_odBoxOk 3
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_82 :
    m8a_15bbaba_odBoxOk 3
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_83 :
    m8a_15bbaba_odBoxOk 3
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_84 :
    m8a_15bbaba_odBoxOk 3
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_85 :
    m8a_15bbaba_odBoxOk 3
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_86 :
    m8a_15bbaba_odBoxOk 3
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_87 :
    m8a_15bbaba_odBoxOk 3
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_88 :
    m8a_15bbaba_odBoxOk 3
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_89 :
    m8a_15bbaba_odBoxOk 3
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_90 :
    m8a_15bbaba_odBoxOk 3
      ⟨335, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_91 :
    m8a_15bbaba_odBoxOk 3
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_92 :
    m8a_15bbaba_odBoxOk 3
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_93 :
    m8a_15bbaba_odBoxOk 3
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_94 :
    m8a_15bbaba_odBoxOk 3
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_95 :
    m8a_15bbaba_odBoxOk 3
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_96 :
    m8a_15bbaba_odBoxOk 3
      ⟨383, 391, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_97 :
    m8a_15bbaba_odBoxOk 3
      ⟨391, 399, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_98 :
    m8a_15bbaba_odBoxOk 3
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_99 :
    m8a_15bbaba_odBoxOk 3
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_100 :
    m8a_15bbaba_odBoxOk 3
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_101 :
    m8a_15bbaba_odBoxOk 3
      ⟨423, 431, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_102 :
    m8a_15bbaba_odBoxOk 3
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_103 :
    m8a_15bbaba_odBoxOk 3
      ⟨439, 455, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_104 :
    m8a_15bbaba_odBoxOk 3
      ⟨455, 471, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_105 :
    m8a_15bbaba_odBoxOk 3
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_106 :
    m8a_15bbaba_odBoxOk 3
      ⟨487, 503, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_107 :
    m8a_15bbaba_odBoxOk 3
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_108 :
    m8a_15bbaba_odBoxOk 3
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_109 :
    m8a_15bbaba_odBoxOk 3
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_110 :
    m8a_15bbaba_odBoxOk 3
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_111 :
    m8a_15bbaba_odBoxOk 3
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_112 :
    m8a_15bbaba_odBoxOk 3
      ⟨583, 599, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_113 :
    m8a_15bbaba_odBoxOk 3
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_114 :
    m8a_15bbaba_odBoxOk 3
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_115 :
    m8a_15bbaba_odBoxOk 3
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_116 :
    m8a_15bbaba_odBoxOk 3
      ⟨647, 663, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_117 :
    m8a_15bbaba_odBoxOk 3
      ⟨663, 695, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_118 :
    m8a_15bbaba_odBoxOk 3
      ⟨695, 727, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_119 :
    m8a_15bbaba_odBoxOk 3
      ⟨727, 759, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_120 :
    m8a_15bbaba_odBoxOk 3
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_121 :
    m8a_15bbaba_odBoxOk 3
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_122 :
    m8a_15bbaba_odBoxOk 3
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_123 :
    m8a_15bbaba_odBoxOk 3
      ⟨855, 887, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_124 :
    m8a_15bbaba_odBoxOk 3
      ⟨887, 919, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_125 :
    m8a_15bbaba_odBoxOk 3
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_126 :
    m8a_15bbaba_odBoxOk 3
      ⟨951, 983, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_127 :
    m8a_15bbaba_odBoxOk 3
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_128 :
    m8a_15bbaba_odBoxOk 3
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_129 :
    m8a_15bbaba_odBoxOk 3
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_130 :
    m8a_15bbaba_odBoxOk 3
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_131 :
    m8a_15bbaba_odBoxOk 3
      ⟨1111, 1175, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_132 :
    m8a_15bbaba_odBoxOk 3
      ⟨1175, 1239, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_133 :
    m8a_15bbaba_odBoxOk 3
      ⟨1239, 1303, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_134 :
    m8a_15bbaba_odBoxOk 3
      ⟨1303, 1367, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_135 :
    m8a_15bbaba_odBoxOk 3
      ⟨1367, 1431, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_136 :
    m8a_15bbaba_odBoxOk 3
      ⟨2862, 2967, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_137 :
    m8a_15bbaba_odBoxOk 3
      ⟨2967, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      227 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      4 1 (m8a_15bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_59 <|
  hr
private theorem m8a_15bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      759 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      227 32 (m8a_15bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_119 <|
  hr
private theorem m8a_15bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      759 32 m8a_15bbaba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbaba_od3_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_15bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbaba_pPos m8a_15bbaba_pNeg m8a_15bbaba_pPosCol m8a_15bbaba_pNegCol
      4120 4122 10235 10240 8000 3
      48 1
      4 1 m8a_15bbaba_od3_boxes = true :=
  m8a_15bbaba_od3_ok_s0 <|
  m8a_15bbaba_od3_ok_s1 <|
  m8a_15bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
