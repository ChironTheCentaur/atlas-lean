/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 3 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od3_0 :
    m8b_15bbaba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_1 :
    m8b_15bbaba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_2 :
    m8b_15bbaba_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_3 :
    m8b_15bbaba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_4 :
    m8b_15bbaba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_5 :
    m8b_15bbaba_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_6 :
    m8b_15bbaba_odBoxOk 3
      ⟨134, 135, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_7 :
    m8b_15bbaba_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_8 :
    m8b_15bbaba_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_9 :
    m8b_15bbaba_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_10 :
    m8b_15bbaba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_11 :
    m8b_15bbaba_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_12 :
    m8b_15bbaba_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_13 :
    m8b_15bbaba_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_14 :
    m8b_15bbaba_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_15 :
    m8b_15bbaba_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_16 :
    m8b_15bbaba_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_17 :
    m8b_15bbaba_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_18 :
    m8b_15bbaba_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_19 :
    m8b_15bbaba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_20 :
    m8b_15bbaba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_21 :
    m8b_15bbaba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_22 :
    m8b_15bbaba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_23 :
    m8b_15bbaba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_24 :
    m8b_15bbaba_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_25 :
    m8b_15bbaba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_26 :
    m8b_15bbaba_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_27 :
    m8b_15bbaba_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_28 :
    m8b_15bbaba_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_29 :
    m8b_15bbaba_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_30 :
    m8b_15bbaba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_31 :
    m8b_15bbaba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_32 :
    m8b_15bbaba_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_33 :
    m8b_15bbaba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_34 :
    m8b_15bbaba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_35 :
    m8b_15bbaba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_36 :
    m8b_15bbaba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_37 :
    m8b_15bbaba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_38 :
    m8b_15bbaba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_39 :
    m8b_15bbaba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_40 :
    m8b_15bbaba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_41 :
    m8b_15bbaba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_42 :
    m8b_15bbaba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_43 :
    m8b_15bbaba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_44 :
    m8b_15bbaba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_45 :
    m8b_15bbaba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_46 :
    m8b_15bbaba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_47 :
    m8b_15bbaba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_48 :
    m8b_15bbaba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_49 :
    m8b_15bbaba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_50 :
    m8b_15bbaba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_51 :
    m8b_15bbaba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_52 :
    m8b_15bbaba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_53 :
    m8b_15bbaba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_54 :
    m8b_15bbaba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_55 :
    m8b_15bbaba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_56 :
    m8b_15bbaba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_57 :
    m8b_15bbaba_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_58 :
    m8b_15bbaba_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_59 :
    m8b_15bbaba_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_60 :
    m8b_15bbaba_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_61 :
    m8b_15bbaba_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_62 :
    m8b_15bbaba_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_63 :
    m8b_15bbaba_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_64 :
    m8b_15bbaba_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_65 :
    m8b_15bbaba_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_66 :
    m8b_15bbaba_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_67 :
    m8b_15bbaba_odBoxOk 3
      ⟨165, 166, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_68 :
    m8b_15bbaba_odBoxOk 3
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_69 :
    m8b_15bbaba_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_70 :
    m8b_15bbaba_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_71 :
    m8b_15bbaba_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_72 :
    m8b_15bbaba_odBoxOk 3
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_73 :
    m8b_15bbaba_odBoxOk 3
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_74 :
    m8b_15bbaba_odBoxOk 3
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_75 :
    m8b_15bbaba_odBoxOk 3
      ⟨173, 174, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_76 :
    m8b_15bbaba_odBoxOk 3
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_77 :
    m8b_15bbaba_odBoxOk 3
      ⟨175, 176, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_78 :
    m8b_15bbaba_odBoxOk 3
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_79 :
    m8b_15bbaba_odBoxOk 3
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_80 :
    m8b_15bbaba_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_81 :
    m8b_15bbaba_odBoxOk 3
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_82 :
    m8b_15bbaba_odBoxOk 3
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_83 :
    m8b_15bbaba_odBoxOk 3
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_84 :
    m8b_15bbaba_odBoxOk 3
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_85 :
    m8b_15bbaba_odBoxOk 3
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_86 :
    m8b_15bbaba_odBoxOk 3
      ⟨96, 97, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_87 :
    m8b_15bbaba_odBoxOk 3
      ⟨97, 99, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_88 :
    m8b_15bbaba_odBoxOk 3
      ⟨99, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_89 :
    m8b_15bbaba_odBoxOk 3
      ⟨101, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_90 :
    m8b_15bbaba_odBoxOk 3
      ⟨103, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_91 :
    m8b_15bbaba_odBoxOk 3
      ⟨105, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_92 :
    m8b_15bbaba_odBoxOk 3
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_93 :
    m8b_15bbaba_odBoxOk 3
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_94 :
    m8b_15bbaba_odBoxOk 3
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_95 :
    m8b_15bbaba_odBoxOk 3
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_96 :
    m8b_15bbaba_odBoxOk 3
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_97 :
    m8b_15bbaba_odBoxOk 3
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_98 :
    m8b_15bbaba_odBoxOk 3
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_99 :
    m8b_15bbaba_odBoxOk 3
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_100 :
    m8b_15bbaba_odBoxOk 3
      ⟨123, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_101 :
    m8b_15bbaba_odBoxOk 3
      ⟨127, 131, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_102 :
    m8b_15bbaba_odBoxOk 3
      ⟨131, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_103 :
    m8b_15bbaba_odBoxOk 3
      ⟨135, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_104 :
    m8b_15bbaba_odBoxOk 3
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_105 :
    m8b_15bbaba_odBoxOk 3
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_106 :
    m8b_15bbaba_odBoxOk 3
      ⟨147, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_107 :
    m8b_15bbaba_odBoxOk 3
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_108 :
    m8b_15bbaba_odBoxOk 3
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_109 :
    m8b_15bbaba_odBoxOk 3
      ⟨159, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_110 :
    m8b_15bbaba_odBoxOk 3
      ⟨163, 167, 16, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_111 :
    m8b_15bbaba_odBoxOk 3
      ⟨167, 171, 16, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_112 :
    m8b_15bbaba_odBoxOk 3
      ⟨171, 175, 16, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_113 :
    m8b_15bbaba_odBoxOk 3
      ⟨175, 179, 16, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_114 :
    m8b_15bbaba_odBoxOk 3
      ⟨179, 183, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_115 :
    m8b_15bbaba_odBoxOk 3
      ⟨183, 187, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_116 :
    m8b_15bbaba_odBoxOk 3
      ⟨187, 191, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_117 :
    m8b_15bbaba_odBoxOk 3
      ⟨191, 195, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_118 :
    m8b_15bbaba_odBoxOk 3
      ⟨195, 199, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_119 :
    m8b_15bbaba_odBoxOk 3
      ⟨199, 203, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_120 :
    m8b_15bbaba_odBoxOk 3
      ⟨203, 207, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_121 :
    m8b_15bbaba_odBoxOk 3
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_122 :
    m8b_15bbaba_odBoxOk 3
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_123 :
    m8b_15bbaba_odBoxOk 3
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_124 :
    m8b_15bbaba_odBoxOk 3
      ⟨219, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_125 :
    m8b_15bbaba_odBoxOk 3
      ⟨223, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_126 :
    m8b_15bbaba_odBoxOk 3
      ⟨227, 231, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_127 :
    m8b_15bbaba_odBoxOk 3
      ⟨231, 239, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_128 :
    m8b_15bbaba_odBoxOk 3
      ⟨239, 247, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_129 :
    m8b_15bbaba_odBoxOk 3
      ⟨247, 255, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_130 :
    m8b_15bbaba_odBoxOk 3
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_131 :
    m8b_15bbaba_odBoxOk 3
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_132 :
    m8b_15bbaba_odBoxOk 3
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_133 :
    m8b_15bbaba_odBoxOk 3
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_134 :
    m8b_15bbaba_odBoxOk 3
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_135 :
    m8b_15bbaba_odBoxOk 3
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_136 :
    m8b_15bbaba_odBoxOk 3
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_137 :
    m8b_15bbaba_odBoxOk 3
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_138 :
    m8b_15bbaba_odBoxOk 3
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_139 :
    m8b_15bbaba_odBoxOk 3
      ⟨327, 343, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_140 :
    m8b_15bbaba_odBoxOk 3
      ⟨343, 359, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_141 :
    m8b_15bbaba_odBoxOk 3
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_142 :
    m8b_15bbaba_odBoxOk 3
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_143 :
    m8b_15bbaba_odBoxOk 3
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_144 :
    m8b_15bbaba_odBoxOk 3
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_145 :
    m8b_15bbaba_odBoxOk 3
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_146 :
    m8b_15bbaba_odBoxOk 3
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_147 :
    m8b_15bbaba_odBoxOk 3
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_148 :
    m8b_15bbaba_odBoxOk 3
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_149 :
    m8b_15bbaba_odBoxOk 3
      ⟨487, 519, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_150 :
    m8b_15bbaba_odBoxOk 3
      ⟨519, 551, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_151 :
    m8b_15bbaba_odBoxOk 3
      ⟨551, 583, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_152 :
    m8b_15bbaba_odBoxOk 3
      ⟨583, 615, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_153 :
    m8b_15bbaba_odBoxOk 3
      ⟨615, 647, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_154 :
    m8b_15bbaba_odBoxOk 3
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_155 :
    m8b_15bbaba_odBoxOk 3
      ⟨679, 711, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_156 :
    m8b_15bbaba_odBoxOk 3
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_157 :
    m8b_15bbaba_odBoxOk 3
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      323 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      4 1 (m8b_15bbaba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_59 <|
  hr
private theorem m8b_15bbaba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      203 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      323 64 (m8b_15bbaba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_119 <|
  hr
private theorem m8b_15bbaba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      203 16 m8b_15bbaba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od3_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbaba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 3
      48 1
      4 1 m8b_15bbaba_od3_boxes = true :=
  m8b_15bbaba_od3_ok_s0 <|
  m8b_15bbaba_od3_ok_s1 <|
  m8b_15bbaba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
