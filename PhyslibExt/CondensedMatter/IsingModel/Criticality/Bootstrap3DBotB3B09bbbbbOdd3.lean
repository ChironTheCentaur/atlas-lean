/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_09bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbbb_od3_0 :
    b3b_09bbbbb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_1 :
    b3b_09bbbbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_2 :
    b3b_09bbbbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_3 :
    b3b_09bbbbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_4 :
    b3b_09bbbbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_5 :
    b3b_09bbbbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_6 :
    b3b_09bbbbb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_7 :
    b3b_09bbbbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_8 :
    b3b_09bbbbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_9 :
    b3b_09bbbbb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_10 :
    b3b_09bbbbb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_11 :
    b3b_09bbbbb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_12 :
    b3b_09bbbbb_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_13 :
    b3b_09bbbbb_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_14 :
    b3b_09bbbbb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_15 :
    b3b_09bbbbb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_16 :
    b3b_09bbbbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_17 :
    b3b_09bbbbb_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_18 :
    b3b_09bbbbb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_19 :
    b3b_09bbbbb_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_20 :
    b3b_09bbbbb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_21 :
    b3b_09bbbbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_22 :
    b3b_09bbbbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_23 :
    b3b_09bbbbb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_24 :
    b3b_09bbbbb_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_25 :
    b3b_09bbbbb_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_26 :
    b3b_09bbbbb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_27 :
    b3b_09bbbbb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_28 :
    b3b_09bbbbb_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_29 :
    b3b_09bbbbb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_30 :
    b3b_09bbbbb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_31 :
    b3b_09bbbbb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_32 :
    b3b_09bbbbb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_33 :
    b3b_09bbbbb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_34 :
    b3b_09bbbbb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_35 :
    b3b_09bbbbb_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_36 :
    b3b_09bbbbb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_37 :
    b3b_09bbbbb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_38 :
    b3b_09bbbbb_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_39 :
    b3b_09bbbbb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_40 :
    b3b_09bbbbb_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_41 :
    b3b_09bbbbb_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_42 :
    b3b_09bbbbb_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_43 :
    b3b_09bbbbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_44 :
    b3b_09bbbbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_45 :
    b3b_09bbbbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_46 :
    b3b_09bbbbb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_47 :
    b3b_09bbbbb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_48 :
    b3b_09bbbbb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_49 :
    b3b_09bbbbb_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_50 :
    b3b_09bbbbb_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_51 :
    b3b_09bbbbb_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_52 :
    b3b_09bbbbb_odBoxOk 3
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_53 :
    b3b_09bbbbb_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_54 :
    b3b_09bbbbb_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_55 :
    b3b_09bbbbb_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_56 :
    b3b_09bbbbb_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_57 :
    b3b_09bbbbb_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_58 :
    b3b_09bbbbb_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_59 :
    b3b_09bbbbb_odBoxOk 3
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_60 :
    b3b_09bbbbb_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_61 :
    b3b_09bbbbb_odBoxOk 3
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_62 :
    b3b_09bbbbb_odBoxOk 3
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_63 :
    b3b_09bbbbb_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_64 :
    b3b_09bbbbb_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_65 :
    b3b_09bbbbb_odBoxOk 3
      ⟨85, 86, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_66 :
    b3b_09bbbbb_odBoxOk 3
      ⟨86, 87, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_67 :
    b3b_09bbbbb_odBoxOk 3
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_68 :
    b3b_09bbbbb_odBoxOk 3
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_69 :
    b3b_09bbbbb_odBoxOk 3
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_70 :
    b3b_09bbbbb_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_71 :
    b3b_09bbbbb_odBoxOk 3
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_72 :
    b3b_09bbbbb_odBoxOk 3
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_73 :
    b3b_09bbbbb_odBoxOk 3
      ⟨93, 94, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_74 :
    b3b_09bbbbb_odBoxOk 3
      ⟨94, 95, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_75 :
    b3b_09bbbbb_odBoxOk 3
      ⟨95, 96, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_76 :
    b3b_09bbbbb_odBoxOk 3
      ⟨96, 97, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_77 :
    b3b_09bbbbb_odBoxOk 3
      ⟨97, 98, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_78 :
    b3b_09bbbbb_odBoxOk 3
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_79 :
    b3b_09bbbbb_odBoxOk 3
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_80 :
    b3b_09bbbbb_odBoxOk 3
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_81 :
    b3b_09bbbbb_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_82 :
    b3b_09bbbbb_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_83 :
    b3b_09bbbbb_odBoxOk 3
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_84 :
    b3b_09bbbbb_odBoxOk 3
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_85 :
    b3b_09bbbbb_odBoxOk 3
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_86 :
    b3b_09bbbbb_odBoxOk 3
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_87 :
    b3b_09bbbbb_odBoxOk 3
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_88 :
    b3b_09bbbbb_odBoxOk 3
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_89 :
    b3b_09bbbbb_odBoxOk 3
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_90 :
    b3b_09bbbbb_odBoxOk 3
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_91 :
    b3b_09bbbbb_odBoxOk 3
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_92 :
    b3b_09bbbbb_odBoxOk 3
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_93 :
    b3b_09bbbbb_odBoxOk 3
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_94 :
    b3b_09bbbbb_odBoxOk 3
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_95 :
    b3b_09bbbbb_odBoxOk 3
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_96 :
    b3b_09bbbbb_odBoxOk 3
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_97 :
    b3b_09bbbbb_odBoxOk 3
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_98 :
    b3b_09bbbbb_odBoxOk 3
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_99 :
    b3b_09bbbbb_odBoxOk 3
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_100 :
    b3b_09bbbbb_odBoxOk 3
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_101 :
    b3b_09bbbbb_odBoxOk 3
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_102 :
    b3b_09bbbbb_odBoxOk 3
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_103 :
    b3b_09bbbbb_odBoxOk 3
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_104 :
    b3b_09bbbbb_odBoxOk 3
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_105 :
    b3b_09bbbbb_odBoxOk 3
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_106 :
    b3b_09bbbbb_odBoxOk 3
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_107 :
    b3b_09bbbbb_odBoxOk 3
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_108 :
    b3b_09bbbbb_odBoxOk 3
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_109 :
    b3b_09bbbbb_odBoxOk 3
      ⟨129, 130, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_110 :
    b3b_09bbbbb_odBoxOk 3
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_111 :
    b3b_09bbbbb_odBoxOk 3
      ⟨131, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_112 :
    b3b_09bbbbb_odBoxOk 3
      ⟨133, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_113 :
    b3b_09bbbbb_odBoxOk 3
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_114 :
    b3b_09bbbbb_odBoxOk 3
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_115 :
    b3b_09bbbbb_odBoxOk 3
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_116 :
    b3b_09bbbbb_odBoxOk 3
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_117 :
    b3b_09bbbbb_odBoxOk 3
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_118 :
    b3b_09bbbbb_odBoxOk 3
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_119 :
    b3b_09bbbbb_odBoxOk 3
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_120 :
    b3b_09bbbbb_odBoxOk 3
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_121 :
    b3b_09bbbbb_odBoxOk 3
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_122 :
    b3b_09bbbbb_odBoxOk 3
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_123 :
    b3b_09bbbbb_odBoxOk 3
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_124 :
    b3b_09bbbbb_odBoxOk 3
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_125 :
    b3b_09bbbbb_odBoxOk 3
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_126 :
    b3b_09bbbbb_odBoxOk 3
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_127 :
    b3b_09bbbbb_odBoxOk 3
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_128 :
    b3b_09bbbbb_odBoxOk 3
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_129 :
    b3b_09bbbbb_odBoxOk 3
      ⟨167, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_130 :
    b3b_09bbbbb_odBoxOk 3
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_131 :
    b3b_09bbbbb_odBoxOk 3
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_132 :
    b3b_09bbbbb_odBoxOk 3
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_133 :
    b3b_09bbbbb_odBoxOk 3
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_134 :
    b3b_09bbbbb_odBoxOk 3
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_135 :
    b3b_09bbbbb_odBoxOk 3
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_136 :
    b3b_09bbbbb_odBoxOk 3
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_137 :
    b3b_09bbbbb_odBoxOk 3
      ⟨199, 203, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_138 :
    b3b_09bbbbb_odBoxOk 3
      ⟨203, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_139 :
    b3b_09bbbbb_odBoxOk 3
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_140 :
    b3b_09bbbbb_odBoxOk 3
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_141 :
    b3b_09bbbbb_odBoxOk 3
      ⟨215, 219, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_142 :
    b3b_09bbbbb_odBoxOk 3
      ⟨219, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_143 :
    b3b_09bbbbb_odBoxOk 3
      ⟨223, 231, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_144 :
    b3b_09bbbbb_odBoxOk 3
      ⟨231, 239, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_145 :
    b3b_09bbbbb_odBoxOk 3
      ⟨239, 247, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_146 :
    b3b_09bbbbb_odBoxOk 3
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_147 :
    b3b_09bbbbb_odBoxOk 3
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_148 :
    b3b_09bbbbb_odBoxOk 3
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_149 :
    b3b_09bbbbb_odBoxOk 3
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_150 :
    b3b_09bbbbb_odBoxOk 3
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_151 :
    b3b_09bbbbb_odBoxOk 3
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_152 :
    b3b_09bbbbb_odBoxOk 3
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_153 :
    b3b_09bbbbb_odBoxOk 3
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_154 :
    b3b_09bbbbb_odBoxOk 3
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_155 :
    b3b_09bbbbb_odBoxOk 3
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_156 :
    b3b_09bbbbb_odBoxOk 3
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_157 :
    b3b_09bbbbb_odBoxOk 3
      ⟨335, 351, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_158 :
    b3b_09bbbbb_odBoxOk 3
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_159 :
    b3b_09bbbbb_odBoxOk 3
      ⟨367, 383, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_160 :
    b3b_09bbbbb_odBoxOk 3
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_161 :
    b3b_09bbbbb_odBoxOk 3
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_162 :
    b3b_09bbbbb_odBoxOk 3
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_163 :
    b3b_09bbbbb_odBoxOk 3
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_164 :
    b3b_09bbbbb_odBoxOk 3
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_165 :
    b3b_09bbbbb_odBoxOk 3
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_166 :
    b3b_09bbbbb_odBoxOk 3
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_167 :
    b3b_09bbbbb_odBoxOk 3
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_168 :
    b3b_09bbbbb_odBoxOk 3
      ⟨511, 527, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_169 :
    b3b_09bbbbb_odBoxOk 3
      ⟨527, 543, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_170 :
    b3b_09bbbbb_odBoxOk 3
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_171 :
    b3b_09bbbbb_odBoxOk 3
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_172 :
    b3b_09bbbbb_odBoxOk 3
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_173 :
    b3b_09bbbbb_odBoxOk 3
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_174 :
    b3b_09bbbbb_odBoxOk 3
      ⟨671, 703, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_175 :
    b3b_09bbbbb_odBoxOk 3
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_176 :
    b3b_09bbbbb_odBoxOk 3
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      165 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      4 1 (b3b_09bbbbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_59 <|
  hr
private theorem b3b_09bbbbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      149 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      165 32 (b3b_09bbbbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_119 <|
  hr
private theorem b3b_09bbbbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      149 16 b3b_09bbbbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od3_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3
      48 1
      4 1 b3b_09bbbbb_od3_boxes = true :=
  b3b_09bbbbb_od3_ok_s0 <|
  b3b_09bbbbb_od3_ok_s1 <|
  b3b_09bbbbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
