/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407baCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5177]x[1.3575,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_07ba_od3_0 :
    b4_07ba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_1 :
    b4_07ba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_2 :
    b4_07ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_3 :
    b4_07ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_4 :
    b4_07ba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_5 :
    b4_07ba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_6 :
    b4_07ba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_7 :
    b4_07ba_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_8 :
    b4_07ba_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_9 :
    b4_07ba_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_10 :
    b4_07ba_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_11 :
    b4_07ba_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_12 :
    b4_07ba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_13 :
    b4_07ba_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_14 :
    b4_07ba_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_15 :
    b4_07ba_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_16 :
    b4_07ba_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_17 :
    b4_07ba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_18 :
    b4_07ba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_19 :
    b4_07ba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_20 :
    b4_07ba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_21 :
    b4_07ba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_22 :
    b4_07ba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_23 :
    b4_07ba_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_24 :
    b4_07ba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_25 :
    b4_07ba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_26 :
    b4_07ba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_27 :
    b4_07ba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_28 :
    b4_07ba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_29 :
    b4_07ba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_30 :
    b4_07ba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_31 :
    b4_07ba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_32 :
    b4_07ba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_33 :
    b4_07ba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_34 :
    b4_07ba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_35 :
    b4_07ba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_36 :
    b4_07ba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_37 :
    b4_07ba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_38 :
    b4_07ba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_39 :
    b4_07ba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_40 :
    b4_07ba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_41 :
    b4_07ba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_42 :
    b4_07ba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_43 :
    b4_07ba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_44 :
    b4_07ba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_45 :
    b4_07ba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_46 :
    b4_07ba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_47 :
    b4_07ba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_48 :
    b4_07ba_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_49 :
    b4_07ba_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_50 :
    b4_07ba_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_51 :
    b4_07ba_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_52 :
    b4_07ba_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_53 :
    b4_07ba_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_54 :
    b4_07ba_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_55 :
    b4_07ba_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_56 :
    b4_07ba_odBoxOk 3
      ⟨164, 165, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_57 :
    b4_07ba_odBoxOk 3
      ⟨165, 166, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_58 :
    b4_07ba_odBoxOk 3
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_59 :
    b4_07ba_odBoxOk 3
      ⟨167, 168, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_60 :
    b4_07ba_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_61 :
    b4_07ba_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_62 :
    b4_07ba_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_63 :
    b4_07ba_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_64 :
    b4_07ba_odBoxOk 3
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_65 :
    b4_07ba_odBoxOk 3
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_66 :
    b4_07ba_odBoxOk 3
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_67 :
    b4_07ba_odBoxOk 3
      ⟨175, 176, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_68 :
    b4_07ba_odBoxOk 3
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_69 :
    b4_07ba_odBoxOk 3
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_70 :
    b4_07ba_odBoxOk 3
      ⟨89, 90, 16, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_71 :
    b4_07ba_odBoxOk 3
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_72 :
    b4_07ba_odBoxOk 3
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_73 :
    b4_07ba_odBoxOk 3
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_74 :
    b4_07ba_odBoxOk 3
      ⟨93, 94, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_75 :
    b4_07ba_odBoxOk 3
      ⟨94, 95, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_76 :
    b4_07ba_odBoxOk 3
      ⟨95, 96, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_77 :
    b4_07ba_odBoxOk 3
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_78 :
    b4_07ba_odBoxOk 3
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_79 :
    b4_07ba_odBoxOk 3
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_80 :
    b4_07ba_odBoxOk 3
      ⟨99, 100, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_81 :
    b4_07ba_odBoxOk 3
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_82 :
    b4_07ba_odBoxOk 3
      ⟨101, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_83 :
    b4_07ba_odBoxOk 3
      ⟨103, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_84 :
    b4_07ba_odBoxOk 3
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_85 :
    b4_07ba_odBoxOk 3
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_86 :
    b4_07ba_odBoxOk 3
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_87 :
    b4_07ba_odBoxOk 3
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_88 :
    b4_07ba_odBoxOk 3
      ⟨113, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_89 :
    b4_07ba_odBoxOk 3
      ⟨115, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_90 :
    b4_07ba_odBoxOk 3
      ⟨117, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_91 :
    b4_07ba_odBoxOk 3
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_92 :
    b4_07ba_odBoxOk 3
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_93 :
    b4_07ba_odBoxOk 3
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_94 :
    b4_07ba_odBoxOk 3
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_95 :
    b4_07ba_odBoxOk 3
      ⟨127, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_96 :
    b4_07ba_odBoxOk 3
      ⟨129, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_97 :
    b4_07ba_odBoxOk 3
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_98 :
    b4_07ba_odBoxOk 3
      ⟨133, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_99 :
    b4_07ba_odBoxOk 3
      ⟨137, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_100 :
    b4_07ba_odBoxOk 3
      ⟨141, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_101 :
    b4_07ba_odBoxOk 3
      ⟨145, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_102 :
    b4_07ba_odBoxOk 3
      ⟨149, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_103 :
    b4_07ba_odBoxOk 3
      ⟨153, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_104 :
    b4_07ba_odBoxOk 3
      ⟨157, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_105 :
    b4_07ba_odBoxOk 3
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_106 :
    b4_07ba_odBoxOk 3
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_107 :
    b4_07ba_odBoxOk 3
      ⟨169, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_108 :
    b4_07ba_odBoxOk 3
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_109 :
    b4_07ba_odBoxOk 3
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_110 :
    b4_07ba_odBoxOk 3
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_111 :
    b4_07ba_odBoxOk 3
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_112 :
    b4_07ba_odBoxOk 3
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_113 :
    b4_07ba_odBoxOk 3
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_114 :
    b4_07ba_odBoxOk 3
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_115 :
    b4_07ba_odBoxOk 3
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_116 :
    b4_07ba_odBoxOk 3
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_117 :
    b4_07ba_odBoxOk 3
      ⟨209, 217, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_118 :
    b4_07ba_odBoxOk 3
      ⟨217, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_119 :
    b4_07ba_odBoxOk 3
      ⟨225, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_120 :
    b4_07ba_odBoxOk 3
      ⟨233, 241, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_121 :
    b4_07ba_odBoxOk 3
      ⟨241, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_122 :
    b4_07ba_odBoxOk 3
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_123 :
    b4_07ba_odBoxOk 3
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_124 :
    b4_07ba_odBoxOk 3
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_125 :
    b4_07ba_odBoxOk 3
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_126 :
    b4_07ba_odBoxOk 3
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_127 :
    b4_07ba_odBoxOk 3
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_128 :
    b4_07ba_odBoxOk 3
      ⟨297, 313, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_129 :
    b4_07ba_odBoxOk 3
      ⟨313, 329, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_130 :
    b4_07ba_odBoxOk 3
      ⟨329, 345, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_131 :
    b4_07ba_odBoxOk 3
      ⟨345, 361, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_132 :
    b4_07ba_odBoxOk 3
      ⟨361, 377, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_133 :
    b4_07ba_odBoxOk 3
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_134 :
    b4_07ba_odBoxOk 3
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_135 :
    b4_07ba_odBoxOk 3
      ⟨409, 425, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_136 :
    b4_07ba_odBoxOk 3
      ⟨425, 441, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_137 :
    b4_07ba_odBoxOk 3
      ⟨441, 473, 16, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_138 :
    b4_07ba_odBoxOk 3
      ⟨473, 505, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_139 :
    b4_07ba_odBoxOk 3
      ⟨505, 537, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_140 :
    b4_07ba_odBoxOk 3
      ⟨537, 569, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_141 :
    b4_07ba_odBoxOk 3
      ⟨569, 601, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_142 :
    b4_07ba_odBoxOk 3
      ⟨601, 633, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_143 :
    b4_07ba_odBoxOk 3
      ⟨633, 665, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_144 :
    b4_07ba_odBoxOk 3
      ⟨665, 697, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_145 :
    b4_07ba_odBoxOk 3
      ⟨697, 729, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_146 :
    b4_07ba_odBoxOk 3
      ⟨729, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      168 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      4 1 (b4_07ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_59 <|
  hr
private theorem b4_07ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      233 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      168 32 (b4_07ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_119 <|
  hr
private theorem b4_07ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      233 16 b4_07ba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07ba_od3_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_07ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07ba_pPos b4_07ba_pNeg b4_07ba_pPosCol b4_07ba_pNegCol
      5170 5177 13575 13600 10000 3
      48 1
      4 1 b4_07ba_od3_boxes = true :=
  b4_07ba_od3_ok_s0 <|
  b4_07ba_od3_ok_s1 <|
  b4_07ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
