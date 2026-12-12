/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0900Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.4,1.4005]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t09_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_00_od4_0 :
    m9t09_00_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_1 :
    m9t09_00_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_2 :
    m9t09_00_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_3 :
    m9t09_00_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_4 :
    m9t09_00_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_5 :
    m9t09_00_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_6 :
    m9t09_00_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_7 :
    m9t09_00_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_8 :
    m9t09_00_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_9 :
    m9t09_00_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_10 :
    m9t09_00_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_11 :
    m9t09_00_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_12 :
    m9t09_00_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_13 :
    m9t09_00_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_14 :
    m9t09_00_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_15 :
    m9t09_00_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_16 :
    m9t09_00_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_17 :
    m9t09_00_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_18 :
    m9t09_00_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_19 :
    m9t09_00_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_20 :
    m9t09_00_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_21 :
    m9t09_00_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_22 :
    m9t09_00_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_23 :
    m9t09_00_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_24 :
    m9t09_00_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_25 :
    m9t09_00_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_26 :
    m9t09_00_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_27 :
    m9t09_00_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_28 :
    m9t09_00_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_29 :
    m9t09_00_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_30 :
    m9t09_00_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_31 :
    m9t09_00_odBoxOk 4
      ⟨198, 199, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_32 :
    m9t09_00_odBoxOk 4
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_33 :
    m9t09_00_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_34 :
    m9t09_00_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_35 :
    m9t09_00_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_36 :
    m9t09_00_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_37 :
    m9t09_00_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_38 :
    m9t09_00_odBoxOk 4
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_39 :
    m9t09_00_odBoxOk 4
      ⟨103, 104, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_40 :
    m9t09_00_odBoxOk 4
      ⟨104, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_41 :
    m9t09_00_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_42 :
    m9t09_00_odBoxOk 4
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_43 :
    m9t09_00_odBoxOk 4
      ⟨107, 108, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_44 :
    m9t09_00_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_45 :
    m9t09_00_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_46 :
    m9t09_00_odBoxOk 4
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_47 :
    m9t09_00_odBoxOk 4
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_48 :
    m9t09_00_odBoxOk 4
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_49 :
    m9t09_00_odBoxOk 4
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_50 :
    m9t09_00_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_51 :
    m9t09_00_odBoxOk 4
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_52 :
    m9t09_00_odBoxOk 4
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_53 :
    m9t09_00_odBoxOk 4
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_54 :
    m9t09_00_odBoxOk 4
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_55 :
    m9t09_00_odBoxOk 4
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_56 :
    m9t09_00_odBoxOk 4
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_57 :
    m9t09_00_odBoxOk 4
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_58 :
    m9t09_00_odBoxOk 4
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_59 :
    m9t09_00_odBoxOk 4
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_60 :
    m9t09_00_odBoxOk 4
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_61 :
    m9t09_00_odBoxOk 4
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_62 :
    m9t09_00_odBoxOk 4
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_63 :
    m9t09_00_odBoxOk 4
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_64 :
    m9t09_00_odBoxOk 4
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_65 :
    m9t09_00_odBoxOk 4
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_66 :
    m9t09_00_odBoxOk 4
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_67 :
    m9t09_00_odBoxOk 4
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_68 :
    m9t09_00_odBoxOk 4
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_69 :
    m9t09_00_odBoxOk 4
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_70 :
    m9t09_00_odBoxOk 4
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_71 :
    m9t09_00_odBoxOk 4
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_72 :
    m9t09_00_odBoxOk 4
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_73 :
    m9t09_00_odBoxOk 4
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_74 :
    m9t09_00_odBoxOk 4
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_75 :
    m9t09_00_odBoxOk 4
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_76 :
    m9t09_00_odBoxOk 4
      ⟨140, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_77 :
    m9t09_00_odBoxOk 4
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_78 :
    m9t09_00_odBoxOk 4
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_79 :
    m9t09_00_odBoxOk 4
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_80 :
    m9t09_00_odBoxOk 4
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_81 :
    m9t09_00_odBoxOk 4
      ⟨145, 146, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_82 :
    m9t09_00_odBoxOk 4
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_83 :
    m9t09_00_odBoxOk 4
      ⟨147, 148, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_84 :
    m9t09_00_odBoxOk 4
      ⟨148, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_85 :
    m9t09_00_odBoxOk 4
      ⟨149, 150, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_86 :
    m9t09_00_odBoxOk 4
      ⟨150, 151, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_87 :
    m9t09_00_odBoxOk 4
      ⟨302, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_88 :
    m9t09_00_odBoxOk 4
      ⟨303, 304, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_89 :
    m9t09_00_odBoxOk 4
      ⟨304, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_90 :
    m9t09_00_odBoxOk 4
      ⟨305, 306, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_91 :
    m9t09_00_odBoxOk 4
      ⟨306, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_92 :
    m9t09_00_odBoxOk 4
      ⟨307, 308, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_93 :
    m9t09_00_odBoxOk 4
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_94 :
    m9t09_00_odBoxOk 4
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_95 :
    m9t09_00_odBoxOk 4
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_96 :
    m9t09_00_odBoxOk 4
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_97 :
    m9t09_00_odBoxOk 4
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_98 :
    m9t09_00_odBoxOk 4
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_99 :
    m9t09_00_odBoxOk 4
      ⟨314, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_100 :
    m9t09_00_odBoxOk 4
      ⟨315, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_101 :
    m9t09_00_odBoxOk 4
      ⟨317, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_102 :
    m9t09_00_odBoxOk 4
      ⟨319, 321, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_103 :
    m9t09_00_odBoxOk 4
      ⟨321, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_104 :
    m9t09_00_odBoxOk 4
      ⟨323, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_105 :
    m9t09_00_odBoxOk 4
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_106 :
    m9t09_00_odBoxOk 4
      ⟨327, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_107 :
    m9t09_00_odBoxOk 4
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_108 :
    m9t09_00_odBoxOk 4
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_109 :
    m9t09_00_odBoxOk 4
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_110 :
    m9t09_00_odBoxOk 4
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_111 :
    m9t09_00_odBoxOk 4
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_112 :
    m9t09_00_odBoxOk 4
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_113 :
    m9t09_00_odBoxOk 4
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_114 :
    m9t09_00_odBoxOk 4
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_115 :
    m9t09_00_odBoxOk 4
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_116 :
    m9t09_00_odBoxOk 4
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_117 :
    m9t09_00_odBoxOk 4
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_118 :
    m9t09_00_odBoxOk 4
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_119 :
    m9t09_00_odBoxOk 4
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_120 :
    m9t09_00_odBoxOk 4
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_121 :
    m9t09_00_odBoxOk 4
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_122 :
    m9t09_00_odBoxOk 4
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_123 :
    m9t09_00_odBoxOk 4
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_124 :
    m9t09_00_odBoxOk 4
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_125 :
    m9t09_00_odBoxOk 4
      ⟨387, 391, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_126 :
    m9t09_00_odBoxOk 4
      ⟨391, 399, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_127 :
    m9t09_00_odBoxOk 4
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_128 :
    m9t09_00_odBoxOk 4
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_129 :
    m9t09_00_odBoxOk 4
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_130 :
    m9t09_00_odBoxOk 4
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_131 :
    m9t09_00_odBoxOk 4
      ⟨431, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_132 :
    m9t09_00_odBoxOk 4
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_133 :
    m9t09_00_odBoxOk 4
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_134 :
    m9t09_00_odBoxOk 4
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_135 :
    m9t09_00_odBoxOk 4
      ⟨463, 471, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_136 :
    m9t09_00_odBoxOk 4
      ⟨471, 479, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_137 :
    m9t09_00_odBoxOk 4
      ⟨479, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_138 :
    m9t09_00_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_139 :
    m9t09_00_odBoxOk 4
      ⟨495, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_140 :
    m9t09_00_odBoxOk 4
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_141 :
    m9t09_00_odBoxOk 4
      ⟨519, 535, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_142 :
    m9t09_00_odBoxOk 4
      ⟨535, 551, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_143 :
    m9t09_00_odBoxOk 4
      ⟨551, 567, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_144 :
    m9t09_00_odBoxOk 4
      ⟨567, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_145 :
    m9t09_00_odBoxOk 4
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_146 :
    m9t09_00_odBoxOk 4
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_147 :
    m9t09_00_odBoxOk 4
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_148 :
    m9t09_00_odBoxOk 4
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_149 :
    m9t09_00_odBoxOk 4
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_150 :
    m9t09_00_odBoxOk 4
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_151 :
    m9t09_00_odBoxOk 4
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_152 :
    m9t09_00_odBoxOk 4
      ⟨695, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_153 :
    m9t09_00_odBoxOk 4
      ⟨711, 727, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_154 :
    m9t09_00_odBoxOk 4
      ⟨727, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_155 :
    m9t09_00_odBoxOk 4
      ⟨743, 775, 32, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_156 :
    m9t09_00_odBoxOk 4
      ⟨775, 807, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_157 :
    m9t09_00_odBoxOk 4
      ⟨807, 839, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_158 :
    m9t09_00_odBoxOk 4
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_159 :
    m9t09_00_odBoxOk 4
      ⟨871, 903, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_160 :
    m9t09_00_odBoxOk 4
      ⟨903, 935, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_161 :
    m9t09_00_odBoxOk 4
      ⟨935, 967, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_162 :
    m9t09_00_odBoxOk 4
      ⟨967, 999, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_163 :
    m9t09_00_odBoxOk 4
      ⟨999, 1031, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_164 :
    m9t09_00_odBoxOk 4
      ⟨1031, 1063, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_165 :
    m9t09_00_odBoxOk 4
      ⟨1063, 1095, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_166 :
    m9t09_00_odBoxOk 4
      ⟨1095, 1127, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_167 :
    m9t09_00_odBoxOk 4
      ⟨1127, 1159, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_168 :
    m9t09_00_odBoxOk 4
      ⟨1159, 1191, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_169 :
    m9t09_00_odBoxOk 4
      ⟨1191, 1223, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_170 :
    m9t09_00_odBoxOk 4
      ⟨1223, 1287, 32, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_171 :
    m9t09_00_odBoxOk 4
      ⟨1287, 1351, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_172 :
    m9t09_00_odBoxOk 4
      ⟨1351, 1415, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_173 :
    m9t09_00_odBoxOk 4
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_174 :
    m9t09_00_odBoxOk 4
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      124 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      5 1 (m9t09_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_59 <|
  hr
private theorem m9t09_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      367 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      124 16 (m9t09_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_119 <|
  hr
private theorem m9t09_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      367 32 m9t09_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_00_od4_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_00_pPos m9t09_00_pNeg m9t09_00_pPosCol m9t09_00_pNegCol
      1030 1032 2800 2801 2000 4
      48 1
      5 1 m9t09_00_od4_boxes = true :=
  m9t09_00_od4_ok_s0 <|
  m9t09_00_od4_ok_s1 <|
  m9t09_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
