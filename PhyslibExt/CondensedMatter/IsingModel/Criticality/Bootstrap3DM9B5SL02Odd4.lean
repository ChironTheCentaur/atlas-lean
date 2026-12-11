/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL02Core

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.51675]x[1.378906,1.379609]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9b5sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_02_od4_0 :
    m9b5sl_02_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_1 :
    m9b5sl_02_odBoxOk 4
      ⟨81, 83, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_2 :
    m9b5sl_02_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_3 :
    m9b5sl_02_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_4 :
    m9b5sl_02_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_5 :
    m9b5sl_02_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_6 :
    m9b5sl_02_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_7 :
    m9b5sl_02_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_8 :
    m9b5sl_02_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_9 :
    m9b5sl_02_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_10 :
    m9b5sl_02_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_11 :
    m9b5sl_02_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_12 :
    m9b5sl_02_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_13 :
    m9b5sl_02_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_14 :
    m9b5sl_02_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_15 :
    m9b5sl_02_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_16 :
    m9b5sl_02_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_17 :
    m9b5sl_02_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_18 :
    m9b5sl_02_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_19 :
    m9b5sl_02_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_20 :
    m9b5sl_02_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_21 :
    m9b5sl_02_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_22 :
    m9b5sl_02_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_23 :
    m9b5sl_02_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_24 :
    m9b5sl_02_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_25 :
    m9b5sl_02_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_26 :
    m9b5sl_02_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_27 :
    m9b5sl_02_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_28 :
    m9b5sl_02_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_29 :
    m9b5sl_02_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_30 :
    m9b5sl_02_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_31 :
    m9b5sl_02_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_32 :
    m9b5sl_02_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_33 :
    m9b5sl_02_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_34 :
    m9b5sl_02_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_35 :
    m9b5sl_02_odBoxOk 4
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_36 :
    m9b5sl_02_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_37 :
    m9b5sl_02_odBoxOk 4
      ⟨103, 104, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_38 :
    m9b5sl_02_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_39 :
    m9b5sl_02_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_40 :
    m9b5sl_02_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_41 :
    m9b5sl_02_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_42 :
    m9b5sl_02_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_43 :
    m9b5sl_02_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_44 :
    m9b5sl_02_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_45 :
    m9b5sl_02_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_46 :
    m9b5sl_02_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_47 :
    m9b5sl_02_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_48 :
    m9b5sl_02_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_49 :
    m9b5sl_02_odBoxOk 4
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_50 :
    m9b5sl_02_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_51 :
    m9b5sl_02_odBoxOk 4
      ⟨117, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_52 :
    m9b5sl_02_odBoxOk 4
      ⟨119, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_53 :
    m9b5sl_02_odBoxOk 4
      ⟨121, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_54 :
    m9b5sl_02_odBoxOk 4
      ⟨123, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_55 :
    m9b5sl_02_odBoxOk 4
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_56 :
    m9b5sl_02_odBoxOk 4
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_57 :
    m9b5sl_02_odBoxOk 4
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_58 :
    m9b5sl_02_odBoxOk 4
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_59 :
    m9b5sl_02_odBoxOk 4
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_60 :
    m9b5sl_02_odBoxOk 4
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_61 :
    m9b5sl_02_odBoxOk 4
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_62 :
    m9b5sl_02_odBoxOk 4
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_63 :
    m9b5sl_02_odBoxOk 4
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_64 :
    m9b5sl_02_odBoxOk 4
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_65 :
    m9b5sl_02_odBoxOk 4
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_66 :
    m9b5sl_02_odBoxOk 4
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_67 :
    m9b5sl_02_odBoxOk 4
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_68 :
    m9b5sl_02_odBoxOk 4
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_69 :
    m9b5sl_02_odBoxOk 4
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_70 :
    m9b5sl_02_odBoxOk 4
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_71 :
    m9b5sl_02_odBoxOk 4
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_72 :
    m9b5sl_02_odBoxOk 4
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_73 :
    m9b5sl_02_odBoxOk 4
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_74 :
    m9b5sl_02_odBoxOk 4
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_75 :
    m9b5sl_02_odBoxOk 4
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_76 :
    m9b5sl_02_odBoxOk 4
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_77 :
    m9b5sl_02_odBoxOk 4
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_78 :
    m9b5sl_02_odBoxOk 4
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_79 :
    m9b5sl_02_odBoxOk 4
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_80 :
    m9b5sl_02_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_81 :
    m9b5sl_02_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_82 :
    m9b5sl_02_odBoxOk 4
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_83 :
    m9b5sl_02_odBoxOk 4
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_84 :
    m9b5sl_02_odBoxOk 4
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_85 :
    m9b5sl_02_odBoxOk 4
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_86 :
    m9b5sl_02_odBoxOk 4
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_87 :
    m9b5sl_02_odBoxOk 4
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_88 :
    m9b5sl_02_odBoxOk 4
      ⟨191, 193, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_89 :
    m9b5sl_02_odBoxOk 4
      ⟨193, 195, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_90 :
    m9b5sl_02_odBoxOk 4
      ⟨195, 199, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_91 :
    m9b5sl_02_odBoxOk 4
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_92 :
    m9b5sl_02_odBoxOk 4
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_93 :
    m9b5sl_02_odBoxOk 4
      ⟨207, 211, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_94 :
    m9b5sl_02_odBoxOk 4
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_95 :
    m9b5sl_02_odBoxOk 4
      ⟨215, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_96 :
    m9b5sl_02_odBoxOk 4
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_97 :
    m9b5sl_02_odBoxOk 4
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_98 :
    m9b5sl_02_odBoxOk 4
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_99 :
    m9b5sl_02_odBoxOk 4
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_100 :
    m9b5sl_02_odBoxOk 4
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_101 :
    m9b5sl_02_odBoxOk 4
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_102 :
    m9b5sl_02_odBoxOk 4
      ⟨243, 247, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_103 :
    m9b5sl_02_odBoxOk 4
      ⟨247, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_104 :
    m9b5sl_02_odBoxOk 4
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_105 :
    m9b5sl_02_odBoxOk 4
      ⟨255, 263, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_106 :
    m9b5sl_02_odBoxOk 4
      ⟨263, 271, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_107 :
    m9b5sl_02_odBoxOk 4
      ⟨271, 279, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_108 :
    m9b5sl_02_odBoxOk 4
      ⟨279, 287, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_109 :
    m9b5sl_02_odBoxOk 4
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_110 :
    m9b5sl_02_odBoxOk 4
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_111 :
    m9b5sl_02_odBoxOk 4
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_112 :
    m9b5sl_02_odBoxOk 4
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_113 :
    m9b5sl_02_odBoxOk 4
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_114 :
    m9b5sl_02_odBoxOk 4
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_115 :
    m9b5sl_02_odBoxOk 4
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_116 :
    m9b5sl_02_odBoxOk 4
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_117 :
    m9b5sl_02_odBoxOk 4
      ⟨351, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_118 :
    m9b5sl_02_odBoxOk 4
      ⟨359, 367, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_119 :
    m9b5sl_02_odBoxOk 4
      ⟨367, 375, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_120 :
    m9b5sl_02_odBoxOk 4
      ⟨375, 391, 16, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_121 :
    m9b5sl_02_odBoxOk 4
      ⟨391, 407, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_122 :
    m9b5sl_02_odBoxOk 4
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_123 :
    m9b5sl_02_odBoxOk 4
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_124 :
    m9b5sl_02_odBoxOk 4
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_125 :
    m9b5sl_02_odBoxOk 4
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_126 :
    m9b5sl_02_odBoxOk 4
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_127 :
    m9b5sl_02_odBoxOk 4
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_128 :
    m9b5sl_02_odBoxOk 4
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_129 :
    m9b5sl_02_odBoxOk 4
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_130 :
    m9b5sl_02_odBoxOk 4
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_131 :
    m9b5sl_02_odBoxOk 4
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_132 :
    m9b5sl_02_odBoxOk 4
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_133 :
    m9b5sl_02_odBoxOk 4
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_134 :
    m9b5sl_02_odBoxOk 4
      ⟨599, 615, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_135 :
    m9b5sl_02_odBoxOk 4
      ⟨615, 647, 16, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_136 :
    m9b5sl_02_odBoxOk 4
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_137 :
    m9b5sl_02_odBoxOk 4
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_138 :
    m9b5sl_02_odBoxOk 4
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_139 :
    m9b5sl_02_odBoxOk 4
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_02_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      135 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      5 1 (m9b5sl_02_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_59 <|
  hr
private theorem m9b5sl_02_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      375 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      135 16 (m9b5sl_02_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_119 <|
  hr
private theorem m9b5sl_02_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      375 16 m9b5sl_02_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_02_od4_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_02_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_02_pPos m9b5sl_02_pNeg m9b5sl_02_pPosCol m9b5sl_02_pNegCol
      33056 33072 88250 88295 64000 4
      48 1
      5 1 m9b5sl_02_od4_boxes = true :=
  m9b5sl_02_od4_ok_s0 <|
  m9b5sl_02_od4_ok_s1 <|
  m9b5sl_02_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
