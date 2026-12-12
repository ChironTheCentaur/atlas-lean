/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A33bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.515]x[1.2775,1.27875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7a_33bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_33bba_od1_0 :
    m7a_33bba_odBoxOk 1
      ⟨64, 65, 32, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_1 :
    m7a_33bba_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_2 :
    m7a_33bba_odBoxOk 1
      ⟨66, 67, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_3 :
    m7a_33bba_odBoxOk 1
      ⟨67, 69, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_4 :
    m7a_33bba_odBoxOk 1
      ⟨69, 71, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_5 :
    m7a_33bba_odBoxOk 1
      ⟨71, 73, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_6 :
    m7a_33bba_odBoxOk 1
      ⟨73, 75, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_7 :
    m7a_33bba_odBoxOk 1
      ⟨75, 77, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_8 :
    m7a_33bba_odBoxOk 1
      ⟨77, 79, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_9 :
    m7a_33bba_odBoxOk 1
      ⟨79, 81, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_10 :
    m7a_33bba_odBoxOk 1
      ⟨81, 83, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_11 :
    m7a_33bba_odBoxOk 1
      ⟨83, 85, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_12 :
    m7a_33bba_odBoxOk 1
      ⟨85, 87, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_13 :
    m7a_33bba_odBoxOk 1
      ⟨87, 89, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_14 :
    m7a_33bba_odBoxOk 1
      ⟨89, 91, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_15 :
    m7a_33bba_odBoxOk 1
      ⟨91, 93, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_16 :
    m7a_33bba_odBoxOk 1
      ⟨93, 95, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_17 :
    m7a_33bba_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_18 :
    m7a_33bba_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_19 :
    m7a_33bba_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_20 :
    m7a_33bba_odBoxOk 1
      ⟨101, 103, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_21 :
    m7a_33bba_odBoxOk 1
      ⟨103, 107, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_22 :
    m7a_33bba_odBoxOk 1
      ⟨107, 111, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_23 :
    m7a_33bba_odBoxOk 1
      ⟨111, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_24 :
    m7a_33bba_odBoxOk 1
      ⟨115, 119, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_25 :
    m7a_33bba_odBoxOk 1
      ⟨119, 123, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_26 :
    m7a_33bba_odBoxOk 1
      ⟨123, 127, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_27 :
    m7a_33bba_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_28 :
    m7a_33bba_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_29 :
    m7a_33bba_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_30 :
    m7a_33bba_odBoxOk 1
      ⟨139, 143, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_31 :
    m7a_33bba_odBoxOk 1
      ⟨143, 147, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_32 :
    m7a_33bba_odBoxOk 1
      ⟨147, 151, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_33 :
    m7a_33bba_odBoxOk 1
      ⟨151, 155, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_34 :
    m7a_33bba_odBoxOk 1
      ⟨155, 159, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_35 :
    m7a_33bba_odBoxOk 1
      ⟨159, 163, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_36 :
    m7a_33bba_odBoxOk 1
      ⟨163, 167, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_37 :
    m7a_33bba_odBoxOk 1
      ⟨167, 171, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_38 :
    m7a_33bba_odBoxOk 1
      ⟨171, 175, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_39 :
    m7a_33bba_odBoxOk 1
      ⟨175, 179, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_40 :
    m7a_33bba_odBoxOk 1
      ⟨179, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_41 :
    m7a_33bba_odBoxOk 1
      ⟨183, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_42 :
    m7a_33bba_odBoxOk 1
      ⟨187, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_43 :
    m7a_33bba_odBoxOk 1
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_44 :
    m7a_33bba_odBoxOk 1
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_45 :
    m7a_33bba_odBoxOk 1
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_46 :
    m7a_33bba_odBoxOk 1
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_47 :
    m7a_33bba_odBoxOk 1
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_48 :
    m7a_33bba_odBoxOk 1
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_49 :
    m7a_33bba_odBoxOk 1
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_50 :
    m7a_33bba_odBoxOk 1
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_51 :
    m7a_33bba_odBoxOk 1
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_52 :
    m7a_33bba_odBoxOk 1
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_53 :
    m7a_33bba_odBoxOk 1
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_54 :
    m7a_33bba_odBoxOk 1
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_55 :
    m7a_33bba_odBoxOk 1
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_56 :
    m7a_33bba_odBoxOk 1
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_57 :
    m7a_33bba_odBoxOk 1
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_58 :
    m7a_33bba_odBoxOk 1
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_59 :
    m7a_33bba_odBoxOk 1
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_60 :
    m7a_33bba_odBoxOk 1
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_61 :
    m7a_33bba_odBoxOk 1
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_62 :
    m7a_33bba_odBoxOk 1
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_63 :
    m7a_33bba_odBoxOk 1
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_64 :
    m7a_33bba_odBoxOk 1
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_65 :
    m7a_33bba_odBoxOk 1
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_66 :
    m7a_33bba_odBoxOk 1
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_67 :
    m7a_33bba_odBoxOk 1
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_68 :
    m7a_33bba_odBoxOk 1
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_69 :
    m7a_33bba_odBoxOk 1
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_70 :
    m7a_33bba_odBoxOk 1
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_71 :
    m7a_33bba_odBoxOk 1
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_72 :
    m7a_33bba_odBoxOk 1
      ⟨307, 311, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_73 :
    m7a_33bba_odBoxOk 1
      ⟨311, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_74 :
    m7a_33bba_odBoxOk 1
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_75 :
    m7a_33bba_odBoxOk 1
      ⟨319, 327, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_76 :
    m7a_33bba_odBoxOk 1
      ⟨327, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_77 :
    m7a_33bba_odBoxOk 1
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_78 :
    m7a_33bba_odBoxOk 1
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_79 :
    m7a_33bba_odBoxOk 1
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_80 :
    m7a_33bba_odBoxOk 1
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_81 :
    m7a_33bba_odBoxOk 1
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_82 :
    m7a_33bba_odBoxOk 1
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_83 :
    m7a_33bba_odBoxOk 1
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_84 :
    m7a_33bba_odBoxOk 1
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_85 :
    m7a_33bba_odBoxOk 1
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_86 :
    m7a_33bba_odBoxOk 1
      ⟨407, 415, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_87 :
    m7a_33bba_odBoxOk 1
      ⟨415, 423, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_88 :
    m7a_33bba_odBoxOk 1
      ⟨423, 431, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_89 :
    m7a_33bba_odBoxOk 1
      ⟨431, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_90 :
    m7a_33bba_odBoxOk 1
      ⟨447, 463, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_91 :
    m7a_33bba_odBoxOk 1
      ⟨463, 479, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_92 :
    m7a_33bba_odBoxOk 1
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_93 :
    m7a_33bba_odBoxOk 1
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_94 :
    m7a_33bba_odBoxOk 1
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_95 :
    m7a_33bba_odBoxOk 1
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_96 :
    m7a_33bba_odBoxOk 1
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_97 :
    m7a_33bba_odBoxOk 1
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_98 :
    m7a_33bba_odBoxOk 1
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_99 :
    m7a_33bba_odBoxOk 1
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_100 :
    m7a_33bba_odBoxOk 1
      ⟨607, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_101 :
    m7a_33bba_odBoxOk 1
      ⟨623, 639, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_102 :
    m7a_33bba_odBoxOk 1
      ⟨639, 671, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_103 :
    m7a_33bba_odBoxOk 1
      ⟨671, 703, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_104 :
    m7a_33bba_odBoxOk 1
      ⟨703, 735, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_105 :
    m7a_33bba_odBoxOk 1
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_106 :
    m7a_33bba_odBoxOk 1
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_107 :
    m7a_33bba_odBoxOk 1
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_108 :
    m7a_33bba_odBoxOk 1
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_109 :
    m7a_33bba_odBoxOk 1
      ⟨863, 895, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_110 :
    m7a_33bba_odBoxOk 1
      ⟨895, 927, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_111 :
    m7a_33bba_odBoxOk 1
      ⟨927, 959, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_112 :
    m7a_33bba_odBoxOk 1
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_113 :
    m7a_33bba_odBoxOk 1
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_114 :
    m7a_33bba_odBoxOk 1
      ⟨1023, 1087, 32, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_115 :
    m7a_33bba_odBoxOk 1
      ⟨1087, 1151, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_116 :
    m7a_33bba_odBoxOk 1
      ⟨1151, 1215, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_117 :
    m7a_33bba_odBoxOk 1
      ⟨1215, 1279, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_118 :
    m7a_33bba_odBoxOk 1
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_119 :
    m7a_33bba_odBoxOk 1
      ⟨1343, 1407, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_120 :
    m7a_33bba_odBoxOk 1
      ⟨1407, 1471, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_121 :
    m7a_33bba_odBoxOk 1
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_33bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      259 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      2 1 (m7a_33bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_59 <|
  hr
private theorem m7a_33bba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      1407 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      259 32 (m7a_33bba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_119 <|
  hr
private theorem m7a_33bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      1407 32 m7a_33bba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_33bba_od1_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_33bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_33bba_pPos m7a_33bba_pNeg m7a_33bba_pPosCol m7a_33bba_pNegCol
      2057 2060 5110 5115 4000 1
      48 1
      2 1 m7a_33bba_od1_boxes = true :=
  m7a_33bba_od1_ok_s0 <|
  m7a_33bba_od1_ok_s1 <|
  m7a_33bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
