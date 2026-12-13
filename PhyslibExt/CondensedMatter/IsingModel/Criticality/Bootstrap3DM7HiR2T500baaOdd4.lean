/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500baaCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.514813]x[1.37075,1.371375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hr2t5_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t5_00baa_od4_0 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨40, 41, 8, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_1 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_2 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_3 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_4 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_5 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_6 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_7 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_8 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_9 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_10 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_11 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_12 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_13 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_14 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_15 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_16 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_17 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_18 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_19 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_20 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_21 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_22 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_23 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_24 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_25 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_26 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_27 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_28 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨198, 199, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_29 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_30 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_31 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_32 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_33 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_34 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_35 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_36 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_37 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_38 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_39 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_40 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_41 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_42 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_43 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨111, 113, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_44 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨113, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_45 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨115, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_46 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨117, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_47 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨119, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_48 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_49 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨123, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_50 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨125, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_51 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_52 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_53 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_54 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_55 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_56 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_57 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_58 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_59 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_60 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_61 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_62 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_63 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_64 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_65 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_66 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_67 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_68 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨161, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_69 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨163, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_70 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨165, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_71 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨167, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_72 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_73 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_74 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_75 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_76 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_77 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_78 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_79 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_80 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_81 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_82 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨189, 193, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_83 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_84 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨197, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_85 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_86 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_87 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_88 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨213, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_89 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨217, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_90 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨221, 225, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_91 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨225, 233, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_92 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨233, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_93 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨241, 249, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_94 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_95 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_96 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_97 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_98 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_99 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_100 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨297, 313, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_101 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨313, 329, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_102 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨329, 345, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_103 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨345, 361, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_104 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨361, 377, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_105 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_106 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨393, 409, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_107 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨409, 425, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_108 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨425, 441, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_109 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨441, 473, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_110 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨473, 505, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_111 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨505, 537, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_112 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨537, 569, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_113 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨569, 601, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_114 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨601, 633, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_115 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨633, 665, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_116 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨665, 697, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_117 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨697, 729, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_118 :
    m7hr2t5_00baa_odBoxOk 4
      ⟨729, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00baa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00baa_pPos m7hr2t5_00baa_pNeg m7hr2t5_00baa_pPosCol m7hr2t5_00baa_pNegCol
      8234 8237 21932 21942 16000 4
      48 1
      145 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00baa_pPos m7hr2t5_00baa_pNeg m7hr2t5_00baa_pPosCol m7hr2t5_00baa_pNegCol
      8234 8237 21932 21942 16000 4
      48 1
      5 1 (m7hr2t5_00baa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_59 <|
  hr
private theorem m7hr2t5_00baa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00baa_pPos m7hr2t5_00baa_pNeg m7hr2t5_00baa_pPosCol m7hr2t5_00baa_pNegCol
      8234 8237 21932 21942 16000 4
      48 1
      145 16 m7hr2t5_00baa_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00baa_od4_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t5_00baa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00baa_pPos m7hr2t5_00baa_pNeg m7hr2t5_00baa_pPosCol m7hr2t5_00baa_pNegCol
      8234 8237 21932 21942 16000 4
      48 1
      5 1 m7hr2t5_00baa_od4_boxes = true :=
  m7hr2t5_00baa_od4_ok_s0 <|
  m7hr2t5_00baa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
