/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 0 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od0_0 :
    sms2_00_odBoxOk 0
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_1 :
    sms2_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_2 :
    sms2_00_odBoxOk 0
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_3 :
    sms2_00_odBoxOk 0
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_4 :
    sms2_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_5 :
    sms2_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_6 :
    sms2_00_odBoxOk 0
      ⟨30, 31, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_7 :
    sms2_00_odBoxOk 0
      ⟨31, 32, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_8 :
    sms2_00_odBoxOk 0
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_9 :
    sms2_00_odBoxOk 0
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_10 :
    sms2_00_odBoxOk 0
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_11 :
    sms2_00_odBoxOk 0
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_12 :
    sms2_00_odBoxOk 0
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_13 :
    sms2_00_odBoxOk 0
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_14 :
    sms2_00_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_15 :
    sms2_00_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_16 :
    sms2_00_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_17 :
    sms2_00_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_18 :
    sms2_00_odBoxOk 0
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_19 :
    sms2_00_odBoxOk 0
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_20 :
    sms2_00_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_21 :
    sms2_00_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_22 :
    sms2_00_odBoxOk 0
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_23 :
    sms2_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_24 :
    sms2_00_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_25 :
    sms2_00_odBoxOk 0
      ⟨49, 50, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_26 :
    sms2_00_odBoxOk 0
      ⟨50, 51, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_27 :
    sms2_00_odBoxOk 0
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_28 :
    sms2_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_29 :
    sms2_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_30 :
    sms2_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_31 :
    sms2_00_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_32 :
    sms2_00_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_33 :
    sms2_00_odBoxOk 0
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_34 :
    sms2_00_odBoxOk 0
      ⟨109, 110, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_35 :
    sms2_00_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_36 :
    sms2_00_odBoxOk 0
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_37 :
    sms2_00_odBoxOk 0
      ⟨222, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_38 :
    sms2_00_odBoxOk 0
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_39 :
    sms2_00_odBoxOk 0
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_40 :
    sms2_00_odBoxOk 0
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_41 :
    sms2_00_odBoxOk 0
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_42 :
    sms2_00_odBoxOk 0
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_43 :
    sms2_00_odBoxOk 0
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_44 :
    sms2_00_odBoxOk 0
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_45 :
    sms2_00_odBoxOk 0
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_46 :
    sms2_00_odBoxOk 0
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_47 :
    sms2_00_odBoxOk 0
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_48 :
    sms2_00_odBoxOk 0
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_49 :
    sms2_00_odBoxOk 0
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_50 :
    sms2_00_odBoxOk 0
      ⟨235, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_51 :
    sms2_00_odBoxOk 0
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_52 :
    sms2_00_odBoxOk 0
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_53 :
    sms2_00_odBoxOk 0
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_54 :
    sms2_00_odBoxOk 0
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_55 :
    sms2_00_odBoxOk 0
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_56 :
    sms2_00_odBoxOk 0
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_57 :
    sms2_00_odBoxOk 0
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_58 :
    sms2_00_odBoxOk 0
      ⟨251, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_59 :
    sms2_00_odBoxOk 0
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_60 :
    sms2_00_odBoxOk 0
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_61 :
    sms2_00_odBoxOk 0
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_62 :
    sms2_00_odBoxOk 0
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_63 :
    sms2_00_odBoxOk 0
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_64 :
    sms2_00_odBoxOk 0
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_65 :
    sms2_00_odBoxOk 0
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_66 :
    sms2_00_odBoxOk 0
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_67 :
    sms2_00_odBoxOk 0
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_68 :
    sms2_00_odBoxOk 0
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_69 :
    sms2_00_odBoxOk 0
      ⟨295, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_70 :
    sms2_00_odBoxOk 0
      ⟨303, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_71 :
    sms2_00_odBoxOk 0
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_72 :
    sms2_00_odBoxOk 0
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_73 :
    sms2_00_odBoxOk 0
      ⟨327, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_74 :
    sms2_00_odBoxOk 0
      ⟨335, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_75 :
    sms2_00_odBoxOk 0
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_76 :
    sms2_00_odBoxOk 0
      ⟨351, 359, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_77 :
    sms2_00_odBoxOk 0
      ⟨359, 367, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_78 :
    sms2_00_odBoxOk 0
      ⟨367, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_79 :
    sms2_00_odBoxOk 0
      ⟨375, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_80 :
    sms2_00_odBoxOk 0
      ⟨383, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_81 :
    sms2_00_odBoxOk 0
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_82 :
    sms2_00_odBoxOk 0
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_83 :
    sms2_00_odBoxOk 0
      ⟨407, 415, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_84 :
    sms2_00_odBoxOk 0
      ⟨415, 431, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_85 :
    sms2_00_odBoxOk 0
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_86 :
    sms2_00_odBoxOk 0
      ⟨447, 463, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_87 :
    sms2_00_odBoxOk 0
      ⟨463, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_88 :
    sms2_00_odBoxOk 0
      ⟨479, 495, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_89 :
    sms2_00_odBoxOk 0
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_90 :
    sms2_00_odBoxOk 0
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_91 :
    sms2_00_odBoxOk 0
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_92 :
    sms2_00_odBoxOk 0
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_93 :
    sms2_00_odBoxOk 0
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_94 :
    sms2_00_odBoxOk 0
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_95 :
    sms2_00_odBoxOk 0
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_96 :
    sms2_00_odBoxOk 0
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_97 :
    sms2_00_odBoxOk 0
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_98 :
    sms2_00_odBoxOk 0
      ⟨639, 655, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_99 :
    sms2_00_odBoxOk 0
      ⟨655, 671, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_100 :
    sms2_00_odBoxOk 0
      ⟨671, 703, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_101 :
    sms2_00_odBoxOk 0
      ⟨703, 735, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_102 :
    sms2_00_odBoxOk 0
      ⟨735, 767, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_103 :
    sms2_00_odBoxOk 0
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_104 :
    sms2_00_odBoxOk 0
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_105 :
    sms2_00_odBoxOk 0
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_106 :
    sms2_00_odBoxOk 0
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_107 :
    sms2_00_odBoxOk 0
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_108 :
    sms2_00_odBoxOk 0
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_109 :
    sms2_00_odBoxOk 0
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_110 :
    sms2_00_odBoxOk 0
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_111 :
    sms2_00_odBoxOk 0
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_112 :
    sms2_00_odBoxOk 0
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_113 :
    sms2_00_odBoxOk 0
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_114 :
    sms2_00_odBoxOk 0
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_115 :
    sms2_00_odBoxOk 0
      ⟨1151, 1215, 32, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_116 :
    sms2_00_odBoxOk 0
      ⟨1215, 1279, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_117 :
    sms2_00_odBoxOk 0
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_118 :
    sms2_00_odBoxOk 0
      ⟨1343, 1407, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_119 :
    sms2_00_odBoxOk 0
      ⟨1407, 1471, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_120 :
    sms2_00_odBoxOk 0
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      259 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      3 1 (sms2_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_59 <|
  hr
private theorem sms2_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      1471 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      259 32 (sms2_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_119 <|
  hr
private theorem sms2_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      1471 32 sms2_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od0_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 0
      48 1
      3 1 sms2_00_od0_boxes = true :=
  sms2_00_od0_ok_s0 <|
  sms2_00_od0_ok_s1 <|
  sms2_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
