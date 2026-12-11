/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od3_0 :
    hr2l_00_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_1 :
    hr2l_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_2 :
    hr2l_00_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_3 :
    hr2l_00_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_4 :
    hr2l_00_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_5 :
    hr2l_00_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_6 :
    hr2l_00_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_7 :
    hr2l_00_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_8 :
    hr2l_00_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_9 :
    hr2l_00_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_10 :
    hr2l_00_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_11 :
    hr2l_00_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_12 :
    hr2l_00_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_13 :
    hr2l_00_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_14 :
    hr2l_00_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_15 :
    hr2l_00_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_16 :
    hr2l_00_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_17 :
    hr2l_00_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_18 :
    hr2l_00_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_19 :
    hr2l_00_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_20 :
    hr2l_00_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_21 :
    hr2l_00_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_22 :
    hr2l_00_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_23 :
    hr2l_00_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_24 :
    hr2l_00_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_25 :
    hr2l_00_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_26 :
    hr2l_00_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_27 :
    hr2l_00_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_28 :
    hr2l_00_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_29 :
    hr2l_00_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_30 :
    hr2l_00_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_31 :
    hr2l_00_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_32 :
    hr2l_00_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_33 :
    hr2l_00_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_34 :
    hr2l_00_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_35 :
    hr2l_00_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_36 :
    hr2l_00_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_37 :
    hr2l_00_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_38 :
    hr2l_00_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_39 :
    hr2l_00_odBoxOk 3
      ⟨298, 299, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_40 :
    hr2l_00_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_41 :
    hr2l_00_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_42 :
    hr2l_00_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_43 :
    hr2l_00_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_44 :
    hr2l_00_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_45 :
    hr2l_00_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_46 :
    hr2l_00_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_47 :
    hr2l_00_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_48 :
    hr2l_00_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_49 :
    hr2l_00_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_50 :
    hr2l_00_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_51 :
    hr2l_00_odBoxOk 3
      ⟨155, 156, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_52 :
    hr2l_00_odBoxOk 3
      ⟨156, 157, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_53 :
    hr2l_00_odBoxOk 3
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_54 :
    hr2l_00_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_55 :
    hr2l_00_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_56 :
    hr2l_00_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_57 :
    hr2l_00_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_58 :
    hr2l_00_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_59 :
    hr2l_00_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_60 :
    hr2l_00_odBoxOk 3
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_61 :
    hr2l_00_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_62 :
    hr2l_00_odBoxOk 3
      ⟨83, 84, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_63 :
    hr2l_00_odBoxOk 3
      ⟨84, 85, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_64 :
    hr2l_00_odBoxOk 3
      ⟨85, 86, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_65 :
    hr2l_00_odBoxOk 3
      ⟨86, 87, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_66 :
    hr2l_00_odBoxOk 3
      ⟨87, 88, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_67 :
    hr2l_00_odBoxOk 3
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_68 :
    hr2l_00_odBoxOk 3
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_69 :
    hr2l_00_odBoxOk 3
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_70 :
    hr2l_00_odBoxOk 3
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_71 :
    hr2l_00_odBoxOk 3
      ⟨92, 93, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_72 :
    hr2l_00_odBoxOk 3
      ⟨93, 95, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_73 :
    hr2l_00_odBoxOk 3
      ⟨95, 97, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_74 :
    hr2l_00_odBoxOk 3
      ⟨97, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_75 :
    hr2l_00_odBoxOk 3
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_76 :
    hr2l_00_odBoxOk 3
      ⟨101, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_77 :
    hr2l_00_odBoxOk 3
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_78 :
    hr2l_00_odBoxOk 3
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_79 :
    hr2l_00_odBoxOk 3
      ⟨107, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_80 :
    hr2l_00_odBoxOk 3
      ⟨109, 111, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_81 :
    hr2l_00_odBoxOk 3
      ⟨111, 115, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_82 :
    hr2l_00_odBoxOk 3
      ⟨115, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_83 :
    hr2l_00_odBoxOk 3
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_84 :
    hr2l_00_odBoxOk 3
      ⟨123, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_85 :
    hr2l_00_odBoxOk 3
      ⟨127, 131, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_86 :
    hr2l_00_odBoxOk 3
      ⟨131, 135, 16, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_87 :
    hr2l_00_odBoxOk 3
      ⟨135, 139, 16, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_88 :
    hr2l_00_odBoxOk 3
      ⟨139, 143, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_89 :
    hr2l_00_odBoxOk 3
      ⟨143, 147, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_90 :
    hr2l_00_odBoxOk 3
      ⟨147, 151, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_91 :
    hr2l_00_odBoxOk 3
      ⟨151, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_92 :
    hr2l_00_odBoxOk 3
      ⟨159, 167, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_93 :
    hr2l_00_odBoxOk 3
      ⟨167, 175, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_94 :
    hr2l_00_odBoxOk 3
      ⟨175, 183, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_95 :
    hr2l_00_odBoxOk 3
      ⟨183, 191, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_96 :
    hr2l_00_odBoxOk 3
      ⟨191, 199, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_97 :
    hr2l_00_odBoxOk 3
      ⟨199, 207, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_98 :
    hr2l_00_odBoxOk 3
      ⟨207, 215, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_99 :
    hr2l_00_odBoxOk 3
      ⟨215, 223, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_100 :
    hr2l_00_odBoxOk 3
      ⟨223, 231, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_101 :
    hr2l_00_odBoxOk 3
      ⟨231, 247, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_102 :
    hr2l_00_odBoxOk 3
      ⟨247, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_103 :
    hr2l_00_odBoxOk 3
      ⟨263, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_104 :
    hr2l_00_odBoxOk 3
      ⟨279, 295, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_105 :
    hr2l_00_odBoxOk 3
      ⟨295, 311, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_106 :
    hr2l_00_odBoxOk 3
      ⟨311, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_107 :
    hr2l_00_odBoxOk 3
      ⟨327, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_108 :
    hr2l_00_odBoxOk 3
      ⟨343, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_109 :
    hr2l_00_odBoxOk 3
      ⟨359, 375, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_110 :
    hr2l_00_odBoxOk 3
      ⟨375, 391, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_111 :
    hr2l_00_odBoxOk 3
      ⟨391, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_112 :
    hr2l_00_odBoxOk 3
      ⟨407, 439, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_113 :
    hr2l_00_odBoxOk 3
      ⟨439, 471, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_114 :
    hr2l_00_odBoxOk 3
      ⟨471, 503, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_115 :
    hr2l_00_odBoxOk 3
      ⟨503, 535, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_116 :
    hr2l_00_odBoxOk 3
      ⟨535, 567, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_117 :
    hr2l_00_odBoxOk 3
      ⟨567, 599, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_118 :
    hr2l_00_odBoxOk 3
      ⟨599, 631, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_119 :
    hr2l_00_odBoxOk 3
      ⟨631, 663, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_120 :
    hr2l_00_odBoxOk 3
      ⟨663, 695, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_121 :
    hr2l_00_odBoxOk 3
      ⟨695, 727, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_122 :
    hr2l_00_odBoxOk 3
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      164 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      4 1 (hr2l_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_59 <|
  hr
private theorem hr2l_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      663 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      164 32 (hr2l_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_119 <|
  hr
private theorem hr2l_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      663 16 hr2l_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od3_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr2l_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 3
      48 1
      4 1 hr2l_00_od3_boxes = true :=
  hr2l_00_od3_ok_s0 <|
  hr2l_00_od3_ok_s1 <|
  hr2l_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
