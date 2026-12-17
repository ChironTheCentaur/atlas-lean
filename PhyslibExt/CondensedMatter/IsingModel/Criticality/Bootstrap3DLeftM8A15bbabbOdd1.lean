/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabbCore

/-!
# Mixed Odd Chunk 1 for `[0.51525,0.5155]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8a_15bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbabb_od1_0 :
    m8a_15bbabb_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_1 :
    m8a_15bbabb_odBoxOk 1
      ⟨129, 130, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_2 :
    m8a_15bbabb_odBoxOk 1
      ⟨65, 66, 32, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_3 :
    m8a_15bbabb_odBoxOk 1
      ⟨66, 67, 32, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_4 :
    m8a_15bbabb_odBoxOk 1
      ⟨67, 68, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_5 :
    m8a_15bbabb_odBoxOk 1
      ⟨68, 69, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_6 :
    m8a_15bbabb_odBoxOk 1
      ⟨69, 70, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_7 :
    m8a_15bbabb_odBoxOk 1
      ⟨70, 71, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_8 :
    m8a_15bbabb_odBoxOk 1
      ⟨71, 73, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_9 :
    m8a_15bbabb_odBoxOk 1
      ⟨73, 75, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_10 :
    m8a_15bbabb_odBoxOk 1
      ⟨75, 77, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_11 :
    m8a_15bbabb_odBoxOk 1
      ⟨77, 79, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_12 :
    m8a_15bbabb_odBoxOk 1
      ⟨79, 81, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_13 :
    m8a_15bbabb_odBoxOk 1
      ⟨81, 82, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_14 :
    m8a_15bbabb_odBoxOk 1
      ⟨82, 83, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_15 :
    m8a_15bbabb_odBoxOk 1
      ⟨83, 85, 32, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_16 :
    m8a_15bbabb_odBoxOk 1
      ⟨85, 87, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_17 :
    m8a_15bbabb_odBoxOk 1
      ⟨87, 89, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_18 :
    m8a_15bbabb_odBoxOk 1
      ⟨89, 91, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_19 :
    m8a_15bbabb_odBoxOk 1
      ⟨91, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_20 :
    m8a_15bbabb_odBoxOk 1
      ⟨93, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_21 :
    m8a_15bbabb_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_22 :
    m8a_15bbabb_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_23 :
    m8a_15bbabb_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_24 :
    m8a_15bbabb_odBoxOk 1
      ⟨101, 103, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_25 :
    m8a_15bbabb_odBoxOk 1
      ⟨103, 105, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_26 :
    m8a_15bbabb_odBoxOk 1
      ⟨105, 107, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_27 :
    m8a_15bbabb_odBoxOk 1
      ⟨107, 109, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_28 :
    m8a_15bbabb_odBoxOk 1
      ⟨109, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_29 :
    m8a_15bbabb_odBoxOk 1
      ⟨113, 117, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_30 :
    m8a_15bbabb_odBoxOk 1
      ⟨117, 121, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_31 :
    m8a_15bbabb_odBoxOk 1
      ⟨121, 125, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_32 :
    m8a_15bbabb_odBoxOk 1
      ⟨125, 129, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_33 :
    m8a_15bbabb_odBoxOk 1
      ⟨129, 133, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_34 :
    m8a_15bbabb_odBoxOk 1
      ⟨133, 137, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_35 :
    m8a_15bbabb_odBoxOk 1
      ⟨137, 141, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_36 :
    m8a_15bbabb_odBoxOk 1
      ⟨141, 145, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_37 :
    m8a_15bbabb_odBoxOk 1
      ⟨145, 149, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_38 :
    m8a_15bbabb_odBoxOk 1
      ⟨149, 153, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_39 :
    m8a_15bbabb_odBoxOk 1
      ⟨153, 157, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_40 :
    m8a_15bbabb_odBoxOk 1
      ⟨157, 161, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_41 :
    m8a_15bbabb_odBoxOk 1
      ⟨161, 165, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_42 :
    m8a_15bbabb_odBoxOk 1
      ⟨165, 169, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_43 :
    m8a_15bbabb_odBoxOk 1
      ⟨169, 173, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_44 :
    m8a_15bbabb_odBoxOk 1
      ⟨173, 177, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_45 :
    m8a_15bbabb_odBoxOk 1
      ⟨177, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_46 :
    m8a_15bbabb_odBoxOk 1
      ⟨181, 185, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_47 :
    m8a_15bbabb_odBoxOk 1
      ⟨185, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_48 :
    m8a_15bbabb_odBoxOk 1
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_49 :
    m8a_15bbabb_odBoxOk 1
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_50 :
    m8a_15bbabb_odBoxOk 1
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_51 :
    m8a_15bbabb_odBoxOk 1
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_52 :
    m8a_15bbabb_odBoxOk 1
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_53 :
    m8a_15bbabb_odBoxOk 1
      ⟨209, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_54 :
    m8a_15bbabb_odBoxOk 1
      ⟨213, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_55 :
    m8a_15bbabb_odBoxOk 1
      ⟨217, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_56 :
    m8a_15bbabb_odBoxOk 1
      ⟨221, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_57 :
    m8a_15bbabb_odBoxOk 1
      ⟨225, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_58 :
    m8a_15bbabb_odBoxOk 1
      ⟨229, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_59 :
    m8a_15bbabb_odBoxOk 1
      ⟨233, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_60 :
    m8a_15bbabb_odBoxOk 1
      ⟨237, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_61 :
    m8a_15bbabb_odBoxOk 1
      ⟨241, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_62 :
    m8a_15bbabb_odBoxOk 1
      ⟨245, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_63 :
    m8a_15bbabb_odBoxOk 1
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_64 :
    m8a_15bbabb_odBoxOk 1
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_65 :
    m8a_15bbabb_odBoxOk 1
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_66 :
    m8a_15bbabb_odBoxOk 1
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_67 :
    m8a_15bbabb_odBoxOk 1
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_68 :
    m8a_15bbabb_odBoxOk 1
      ⟨259, 263, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_69 :
    m8a_15bbabb_odBoxOk 1
      ⟨263, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_70 :
    m8a_15bbabb_odBoxOk 1
      ⟨267, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_71 :
    m8a_15bbabb_odBoxOk 1
      ⟨271, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_72 :
    m8a_15bbabb_odBoxOk 1
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_73 :
    m8a_15bbabb_odBoxOk 1
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_74 :
    m8a_15bbabb_odBoxOk 1
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_75 :
    m8a_15bbabb_odBoxOk 1
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_76 :
    m8a_15bbabb_odBoxOk 1
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_77 :
    m8a_15bbabb_odBoxOk 1
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_78 :
    m8a_15bbabb_odBoxOk 1
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_79 :
    m8a_15bbabb_odBoxOk 1
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_80 :
    m8a_15bbabb_odBoxOk 1
      ⟨307, 311, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_81 :
    m8a_15bbabb_odBoxOk 1
      ⟨311, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_82 :
    m8a_15bbabb_odBoxOk 1
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_83 :
    m8a_15bbabb_odBoxOk 1
      ⟨319, 327, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_84 :
    m8a_15bbabb_odBoxOk 1
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_85 :
    m8a_15bbabb_odBoxOk 1
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_86 :
    m8a_15bbabb_odBoxOk 1
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_87 :
    m8a_15bbabb_odBoxOk 1
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_88 :
    m8a_15bbabb_odBoxOk 1
      ⟨359, 367, 32, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_89 :
    m8a_15bbabb_odBoxOk 1
      ⟨367, 375, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_90 :
    m8a_15bbabb_odBoxOk 1
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_91 :
    m8a_15bbabb_odBoxOk 1
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_92 :
    m8a_15bbabb_odBoxOk 1
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_93 :
    m8a_15bbabb_odBoxOk 1
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_94 :
    m8a_15bbabb_odBoxOk 1
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_95 :
    m8a_15bbabb_odBoxOk 1
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_96 :
    m8a_15bbabb_odBoxOk 1
      ⟨423, 431, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_97 :
    m8a_15bbabb_odBoxOk 1
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_98 :
    m8a_15bbabb_odBoxOk 1
      ⟨447, 463, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_99 :
    m8a_15bbabb_odBoxOk 1
      ⟨463, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_100 :
    m8a_15bbabb_odBoxOk 1
      ⟨479, 495, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_101 :
    m8a_15bbabb_odBoxOk 1
      ⟨495, 511, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_102 :
    m8a_15bbabb_odBoxOk 1
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_103 :
    m8a_15bbabb_odBoxOk 1
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_104 :
    m8a_15bbabb_odBoxOk 1
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_105 :
    m8a_15bbabb_odBoxOk 1
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_106 :
    m8a_15bbabb_odBoxOk 1
      ⟨575, 591, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_107 :
    m8a_15bbabb_odBoxOk 1
      ⟨591, 607, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_108 :
    m8a_15bbabb_odBoxOk 1
      ⟨607, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_109 :
    m8a_15bbabb_odBoxOk 1
      ⟨623, 639, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_110 :
    m8a_15bbabb_odBoxOk 1
      ⟨639, 655, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_111 :
    m8a_15bbabb_odBoxOk 1
      ⟨655, 687, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_112 :
    m8a_15bbabb_odBoxOk 1
      ⟨687, 719, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_113 :
    m8a_15bbabb_odBoxOk 1
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_114 :
    m8a_15bbabb_odBoxOk 1
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_115 :
    m8a_15bbabb_odBoxOk 1
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_116 :
    m8a_15bbabb_odBoxOk 1
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_117 :
    m8a_15bbabb_odBoxOk 1
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_118 :
    m8a_15bbabb_odBoxOk 1
      ⟨879, 911, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_119 :
    m8a_15bbabb_odBoxOk 1
      ⟨911, 943, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_120 :
    m8a_15bbabb_odBoxOk 1
      ⟨943, 975, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_121 :
    m8a_15bbabb_odBoxOk 1
      ⟨975, 1007, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_122 :
    m8a_15bbabb_odBoxOk 1
      ⟨1007, 1039, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_123 :
    m8a_15bbabb_odBoxOk 1
      ⟨1039, 1071, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_124 :
    m8a_15bbabb_odBoxOk 1
      ⟨1071, 1103, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_125 :
    m8a_15bbabb_odBoxOk 1
      ⟨1103, 1167, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_126 :
    m8a_15bbabb_odBoxOk 1
      ⟨1167, 1231, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_127 :
    m8a_15bbabb_odBoxOk 1
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_128 :
    m8a_15bbabb_odBoxOk 1
      ⟨1295, 1359, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_129 :
    m8a_15bbabb_odBoxOk 1
      ⟨1359, 1423, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_130 :
    m8a_15bbabb_odBoxOk 1
      ⟨2846, 2959, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_131 :
    m8a_15bbabb_odBoxOk 1
      ⟨2959, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      237 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      2 1 (m8a_15bbabb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_59 <|
  hr
private theorem m8a_15bbabb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      943 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      237 32 (m8a_15bbabb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_119 <|
  hr
private theorem m8a_15bbabb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      943 32 m8a_15bbabb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od1_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_15bbabb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 1
      48 1
      2 1 m8a_15bbabb_od1_boxes = true :=
  m8a_15bbabb_od1_ok_s0 <|
  m8a_15bbabb_od1_ok_s1 <|
  m8a_15bbabb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
