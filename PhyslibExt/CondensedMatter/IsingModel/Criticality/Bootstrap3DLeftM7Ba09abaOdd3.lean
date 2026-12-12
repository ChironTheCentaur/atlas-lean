/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.29,1.29125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_09aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09aba_od3_0 :
    m7ba_09aba_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_1 :
    m7ba_09aba_odBoxOk 3
      ⟨129, 130, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_2 :
    m7ba_09aba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_3 :
    m7ba_09aba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_4 :
    m7ba_09aba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_5 :
    m7ba_09aba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_6 :
    m7ba_09aba_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_7 :
    m7ba_09aba_odBoxOk 3
      ⟨270, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_8 :
    m7ba_09aba_odBoxOk 3
      ⟨271, 272, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_9 :
    m7ba_09aba_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_10 :
    m7ba_09aba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_11 :
    m7ba_09aba_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_12 :
    m7ba_09aba_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_13 :
    m7ba_09aba_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_14 :
    m7ba_09aba_odBoxOk 3
      ⟨277, 278, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_15 :
    m7ba_09aba_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_16 :
    m7ba_09aba_odBoxOk 3
      ⟨279, 280, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_17 :
    m7ba_09aba_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_18 :
    m7ba_09aba_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_19 :
    m7ba_09aba_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_20 :
    m7ba_09aba_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_21 :
    m7ba_09aba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_22 :
    m7ba_09aba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_23 :
    m7ba_09aba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_24 :
    m7ba_09aba_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_25 :
    m7ba_09aba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_26 :
    m7ba_09aba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_27 :
    m7ba_09aba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_28 :
    m7ba_09aba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_29 :
    m7ba_09aba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_30 :
    m7ba_09aba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_31 :
    m7ba_09aba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_32 :
    m7ba_09aba_odBoxOk 3
      ⟨295, 296, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_33 :
    m7ba_09aba_odBoxOk 3
      ⟨148, 149, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_34 :
    m7ba_09aba_odBoxOk 3
      ⟨149, 150, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_35 :
    m7ba_09aba_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_36 :
    m7ba_09aba_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_37 :
    m7ba_09aba_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_38 :
    m7ba_09aba_odBoxOk 3
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_39 :
    m7ba_09aba_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_40 :
    m7ba_09aba_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_41 :
    m7ba_09aba_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_42 :
    m7ba_09aba_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_43 :
    m7ba_09aba_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_44 :
    m7ba_09aba_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_45 :
    m7ba_09aba_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_46 :
    m7ba_09aba_odBoxOk 3
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_47 :
    m7ba_09aba_odBoxOk 3
      ⟨162, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_48 :
    m7ba_09aba_odBoxOk 3
      ⟨163, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_49 :
    m7ba_09aba_odBoxOk 3
      ⟨165, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_50 :
    m7ba_09aba_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_51 :
    m7ba_09aba_odBoxOk 3
      ⟨169, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_52 :
    m7ba_09aba_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_53 :
    m7ba_09aba_odBoxOk 3
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_54 :
    m7ba_09aba_odBoxOk 3
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_55 :
    m7ba_09aba_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_56 :
    m7ba_09aba_odBoxOk 3
      ⟨179, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_57 :
    m7ba_09aba_odBoxOk 3
      ⟨181, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_58 :
    m7ba_09aba_odBoxOk 3
      ⟨183, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_59 :
    m7ba_09aba_odBoxOk 3
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_60 :
    m7ba_09aba_odBoxOk 3
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_61 :
    m7ba_09aba_odBoxOk 3
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_62 :
    m7ba_09aba_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_63 :
    m7ba_09aba_odBoxOk 3
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_64 :
    m7ba_09aba_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_65 :
    m7ba_09aba_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_66 :
    m7ba_09aba_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_67 :
    m7ba_09aba_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_68 :
    m7ba_09aba_odBoxOk 3
      ⟨223, 231, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_69 :
    m7ba_09aba_odBoxOk 3
      ⟨231, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_70 :
    m7ba_09aba_odBoxOk 3
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_71 :
    m7ba_09aba_odBoxOk 3
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_72 :
    m7ba_09aba_odBoxOk 3
      ⟨255, 263, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_73 :
    m7ba_09aba_odBoxOk 3
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_74 :
    m7ba_09aba_odBoxOk 3
      ⟨271, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_75 :
    m7ba_09aba_odBoxOk 3
      ⟨279, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_76 :
    m7ba_09aba_odBoxOk 3
      ⟨287, 295, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_77 :
    m7ba_09aba_odBoxOk 3
      ⟨295, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_78 :
    m7ba_09aba_odBoxOk 3
      ⟨303, 311, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_79 :
    m7ba_09aba_odBoxOk 3
      ⟨311, 319, 32, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_80 :
    m7ba_09aba_odBoxOk 3
      ⟨319, 327, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_81 :
    m7ba_09aba_odBoxOk 3
      ⟨327, 335, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_82 :
    m7ba_09aba_odBoxOk 3
      ⟨335, 343, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_83 :
    m7ba_09aba_odBoxOk 3
      ⟨343, 351, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_84 :
    m7ba_09aba_odBoxOk 3
      ⟨351, 367, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_85 :
    m7ba_09aba_odBoxOk 3
      ⟨367, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_86 :
    m7ba_09aba_odBoxOk 3
      ⟨383, 399, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_87 :
    m7ba_09aba_odBoxOk 3
      ⟨399, 415, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_88 :
    m7ba_09aba_odBoxOk 3
      ⟨415, 431, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_89 :
    m7ba_09aba_odBoxOk 3
      ⟨431, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_90 :
    m7ba_09aba_odBoxOk 3
      ⟨447, 463, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_91 :
    m7ba_09aba_odBoxOk 3
      ⟨463, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_92 :
    m7ba_09aba_odBoxOk 3
      ⟨479, 495, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_93 :
    m7ba_09aba_odBoxOk 3
      ⟨495, 511, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_94 :
    m7ba_09aba_odBoxOk 3
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_95 :
    m7ba_09aba_odBoxOk 3
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_96 :
    m7ba_09aba_odBoxOk 3
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_97 :
    m7ba_09aba_odBoxOk 3
      ⟨559, 575, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_98 :
    m7ba_09aba_odBoxOk 3
      ⟨575, 591, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_99 :
    m7ba_09aba_odBoxOk 3
      ⟨591, 607, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_100 :
    m7ba_09aba_odBoxOk 3
      ⟨607, 639, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_101 :
    m7ba_09aba_odBoxOk 3
      ⟨639, 671, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_102 :
    m7ba_09aba_odBoxOk 3
      ⟨671, 703, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_103 :
    m7ba_09aba_odBoxOk 3
      ⟨703, 735, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_104 :
    m7ba_09aba_odBoxOk 3
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_105 :
    m7ba_09aba_odBoxOk 3
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_106 :
    m7ba_09aba_odBoxOk 3
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_107 :
    m7ba_09aba_odBoxOk 3
      ⟨831, 863, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_108 :
    m7ba_09aba_odBoxOk 3
      ⟨863, 895, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_109 :
    m7ba_09aba_odBoxOk 3
      ⟨895, 927, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_110 :
    m7ba_09aba_odBoxOk 3
      ⟨927, 959, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_111 :
    m7ba_09aba_odBoxOk 3
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_112 :
    m7ba_09aba_odBoxOk 3
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_113 :
    m7ba_09aba_odBoxOk 3
      ⟨1023, 1087, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_114 :
    m7ba_09aba_odBoxOk 3
      ⟨1087, 1151, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_115 :
    m7ba_09aba_odBoxOk 3
      ⟨1151, 1215, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_116 :
    m7ba_09aba_odBoxOk 3
      ⟨1215, 1279, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_117 :
    m7ba_09aba_odBoxOk 3
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_118 :
    m7ba_09aba_odBoxOk 3
      ⟨1343, 1407, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_119 :
    m7ba_09aba_odBoxOk 3
      ⟨1407, 1471, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_120 :
    m7ba_09aba_odBoxOk 3
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      191 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      4 1 (m7ba_09aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_59 <|
  hr
private theorem m7ba_09aba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      1471 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      191 32 (m7ba_09aba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_119 <|
  hr
private theorem m7ba_09aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      1471 32 m7ba_09aba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od3_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_09aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 3
      48 1
      4 1 m7ba_09aba_od3_boxes = true :=
  m7ba_09aba_od3_ok_s0 <|
  m7ba_09aba_od3_ok_s1 <|
  m7ba_09aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
